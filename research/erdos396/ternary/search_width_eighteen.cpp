// Search the width-18 ternary family in increasing binary-mask order.
// Each output row gives one deficient prime for its mask, or zero for a survivor.
// Build with: clang++ -O3 -std=c++17 search_width_eighteen.cpp -o search_width_eighteen
// The Python driver covers all 25 free digits and checks every emitted prime.

#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <string>

using u64 = std::uint64_t;
using u128 = __uint128_t;

u64 mulMod(u64 left, u64 right, u64 modulus) {
    return static_cast<u64>(static_cast<u128>(left) * right % modulus);
}

u64 powerMod(u64 base, u64 exponent, u64 modulus) {
    u64 result = 1;
    while (exponent != 0) {
        if ((exponent & 1) != 0) {
            result = mulMod(result, base, modulus);
        }
        exponent >>= 1;
        base = mulMod(base, base, modulus);
    }
    return result;
}

bool prime(u64 value) {
    for (u64 small : {2, 3, 5, 7, 11, 13}) {
        if (value % small == 0) {
            return value == small;
        }
    }
    if (value < 2) {
        return false;
    }
    const int twos = __builtin_ctzll(value - 1);
    const u64 oddPart = (value - 1) >> twos;
    for (u64 base : {2ULL, 325ULL, 9375ULL, 28178ULL, 450775ULL, 9780504ULL, 1795265022ULL}) {
        const u64 residue = base % value;
        if (residue == 0) {
            continue;
        }
        u64 power = powerMod(residue, oddPart, value);
        if (power == 1 || power == value - 1) {
            continue;
        }
        bool passed = false;
        for (int index = 1; index < twos; ++index) {
            power = mulMod(power, power, value);
            if (power == value - 1) {
                passed = true;
                break;
            }
        }
        if (!passed) {
            return false;
        }
    }
    return true;
}

u64 properFactor(u64 composite) {
    for (u64 constant = 1; ; ++constant) {
        auto advance = [composite, constant](u64 x) {
            return static_cast<u64>((static_cast<u128>(mulMod(x, x, composite)) + constant) % composite);
        };
        u64 slow = 2;
        u64 fast = 2;
        for (int steps = 0; steps < 20000; ++steps) {
            slow = advance(slow);
            fast = advance(advance(fast));
            const u64 distance = slow > fast ? slow - fast : fast - slow;
            const u64 factor = std::gcd(distance, composite);
            if (factor == composite) {
                break;
            }
            if (factor > 1) {
                return factor;
            }
        }
    }
}

int binomialValuation(u64 n, u64 p) {
    const u64 doubled = 2 * n;
    int count = 0;
    for (u64 power = p; power <= doubled; power *= p) {
        count += 2 * (n % power) >= power;
        if (power > doubled / p) {
            break;
        }
    }
    return count;
}

int valuation(u64 n, u64 p) {
    int exponent = 0;
    while (n % p == 0) {
        n /= p;
        ++exponent;
    }
    return exponent;
}

constexpr std::array<u64, 25> smallPrimes {
    2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47,
    53, 59, 61, 67, 71, 73, 79, 83, 89, 97
};

u64 firstDeficientPrime(u64 remainder, u64 original, u64 endpoint) {
    if (remainder == 1) {
        return 0;
    }
    if (prime(remainder)) {
        return valuation(original, remainder) > binomialValuation(endpoint, remainder) ? remainder : 0;
    }
    const u64 factor = properFactor(remainder);
    const u64 cofactor = remainder / factor;
    const u64 failure = firstDeficientPrime(std::min(factor, cofactor), original, endpoint);
    if (failure != 0) {
        return failure;
    }
    return firstDeficientPrime(std::max(factor, cofactor), original, endpoint);
}

// A prime below the width may divide several terms. Each larger prime can divide at most one.
u64 obstruction(u64 endpoint) {
    constexpr int width = 18;
    for (u64 p : smallPrimes) {
        if (p >= width) {
            break;
        }
        int demand = 0;
        for (int offset = 0; offset < width; ++offset) {
            demand += valuation(endpoint - offset, p);
        }
        if (demand > binomialValuation(endpoint, p)) {
            return p;
        }
    }
    for (int offset : {1, 3, 0, 4, 2, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17}) {
        const u64 original = endpoint - offset;
        u64 remainder = original;
        for (u64 p : smallPrimes) {
            int exponent = 0;
            while (remainder % p == 0) {
                remainder /= p;
                ++exponent;
            }
            if (p >= width && exponent > 0 && exponent > binomialValuation(endpoint, p)) {
                return p;
            }
        }
        const u64 failure = firstDeficientPrime(remainder, original, endpoint);
        if (failure != 0) {
            return failure;
        }
    }
    return 0;
}

int main(int argc, char** argv) {
    if (argc != 2 && argc != 4) {
        throw std::invalid_argument("Usage: search_width_eighteen DIGITS [START STOP]");
    }
    const int digits = std::stoi(argv[1]);
    if (digits < 1 || digits > 25) {
        throw std::invalid_argument("The digit count must be between 1 and 25");
    }
    const u64 maskLimit = 1ULL << digits;
    const u64 firstMask = argc == 4 ? std::stoull(argv[2]) : 0;
    const u64 stopMask = argc == 4 ? std::stoull(argv[3]) : maskLimit;
    if (firstMask >= stopMask || stopMask > maskLimit) {
        throw std::invalid_argument("The half-open mask range must be nonempty and inside the digit count");
    }
    std::array<u64, 36> powers {1};
    for (std::size_t index = 1; index < powers.size(); ++index) {
        powers[index] = 3 * powers[index - 1];
    }
    u64 first = (powers[9] + 1) / 2 + powers[35];
    for (int digit = 0; digit < digits; ++digit) {
        if ((firstMask & (1ULL << digit)) != 0) {
            first += powers[10 + digit];
        }
    }
    const auto start = std::chrono::steady_clock::now();
    u64 endpoint = first;
    for (u64 mask = firstMask; mask < stopMask; ++mask) {
        const u64 bad = obstruction(endpoint);
        std::cout << bad << '\n';
        if (bad == 0) {
            std::cerr << "Candidate witness " << endpoint << " at mask " << mask << '\n';
            return 3;
        }
        if (mask + 1 < stopMask) {
            const auto digit = __builtin_ctzll(mask + 1);
            // The increment sets one ternary digit and clears its lower ternary digits.
            endpoint += powers[10] * ((powers[digit] + 1) / 2);
        }
    }
    const double elapsed = std::chrono::duration<double>(std::chrono::steady_clock::now() - start).count();
    std::cerr << (stopMask - firstMask) << " endpoints from " << first << " through " << endpoint
              << " at masks [" << firstMask << ", " << stopMask << "), 0 surviving, "
              << elapsed << " wall seconds\n";
}
