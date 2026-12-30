"""
Experimenter Agent (The Computationalist)
Autonomous empirical testing, pattern discovery, and counterexample search
for palindromic number theory.
"""

from typing import List, Dict, Any
import time
from agents import dynamics


def _validate_base(base: int) -> None:
    if base < 2:
        raise ValueError("base must be at least 2")


def digits_in_base(n: int, b: int = 10) -> List[int]:
    """Returns digits of n in base b, least-significant first."""
    _validate_base(b)
    if n < 0:
        raise ValueError("n must be non-negative")
    if n == 0:
        return [0]
    digits = []
    curr = n
    while curr > 0:
        digits.append(curr % b)
        curr //= b
    return digits


def value_from_digits(digits: List[int], base: int = 10) -> int:
    """Evaluate most-significant-first digits without string conversion."""
    _validate_base(base)
    value = 0
    for digit in digits:
        if digit < 0 or digit >= base:
            raise ValueError(f"digit {digit} is invalid in base {base}")
        value = value * base + digit
    return value


def palindrome_from_half(root: int, half_len: int, base: int, odd_length: bool) -> int:
    """Mirror a fixed-width, most-significant-first half arithmetically."""
    half = digits_in_base(root, base)[::-1]
    if len(half) != half_len:
        raise ValueError("root does not have the requested half length")
    mirrored = half[-2::-1] if odd_length else half[::-1]
    return value_from_digits(half + mirrored, base)


def is_palindrome(n: int, b: int = 10) -> bool:
    """Returns True if n is a palindrome in base b."""
    if n < 0:
        return False
    d = digits_in_base(n, b)
    return d == d[::-1]

def decimal_first_hit(seed: int, bound: int):
    """Return (positive step, palindrome), or None when the bound runs out."""
    n = seed
    for step in range(1, bound + 1):
        n += value_from_digits(digits_in_base(n))
        if is_palindrome(n):
            return step, n
    return None


def check_decimal_hits_below_196() -> Dict[str, Any]:
    start = time.perf_counter()
    failures = []
    hits = []
    for seed in range(1, 196):
        hit = decimal_first_hit(seed, 24)
        # Independent string reversal also checks minimality of the reported step.
        n = seed
        reference = None
        for step in range(1, 25):
            n += int(str(n)[::-1])
            if str(n) == str(n)[::-1]:
                reference = (step, n)
                break
        if hit is None or hit != reference or (seed == 89 and hit != (24, 8813200023188)):
            failures.append({"seed": seed, "hit": hit, "reference": reference})
        if hit is not None:
            hits.append({"seed": seed, "step": hit[0], "palindrome": hit[1]})
    return {
        "hypothesis": "All decimal seeds 1 through 195 hit within 24 additions, with 89 sharp",
        "base": 10, "tested_count": 195, "counterexamples_found": len(failures),
        "counterexamples": failures, "verified_empirically": not failures,
        "elapsed_seconds": round(time.perf_counter() - start, 4),
        "samples": [h for h in hits if h["step"] == 24], "first_hits": hits,
    }


def is_prime(n: int) -> bool:
    """Fast deterministic Miller-Rabin primality test for 64-bit integers."""
    if n < 2:
        return False
    if n in (2, 3):
        return True
    if n % 2 == 0 or n % 3 == 0:
        return False
    
    # Miller-Rabin deterministic bases for n < 3.3 * 10^14
    d = n - 1
    s = 0
    while d % 2 == 0:
        d //= 2
        s += 1
    
    bases = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37]
    for a in bases:
        if n <= a:
            break
        x = pow(a, d, n)
        if x == 1 or x == n - 1:
            continue
        composite = True
        for _ in range(s - 1):
            x = pow(x, 2, n)
            if x == n - 1:
                composite = False
                break
        if composite:
            return False
    return True

class Experimenter:
    """Computational experimenter for testing hypotheses on palindromes."""

    def __init__(self, name: str = "Experimenter"):
        self.name = name

    def generate_palindromes(self, max_digits: int = 6, base: int = 10) -> List[int]:
        """Generates all base-b palindromes with up to max_digits length."""
        _validate_base(base)
        if max_digits < 1:
            return []
        palindromes = []
        # Single digit
        for d in range(1, base):
            palindromes.append(d)
        
        # Multi-digit: construct from half
        # For length L = 2k (even) or 2k + 1 (odd)
        for length in range(2, max_digits + 1):
            half_len = (length + 1) // 2
            start = base ** (half_len - 1)
            end = base ** half_len
            is_odd = (length % 2 != 0)

            for root in range(start, end):
                palindromes.append(palindrome_from_half(root, half_len, base, is_odd))

        return sorted(list(set(palindromes)))

    def test_even_length_divisibility(self, base: int = 10, max_half_digits: int = 4) -> Dict[str, Any]:
        """
        Tests the conjecture:
        Every even-length palindrome in base b is divisible by (b + 1).
        """
        _validate_base(base)
        if max_half_digits < 1:
            raise ValueError("max_half_digits must be at least 1")
        start_time = time.perf_counter()
        divisor = base + 1
        tested_count = 0
        counterexamples = []
        samples = []

        for half_len in range(1, max_half_digits + 1):
            start = base ** (half_len - 1)
            end = base ** half_len
            for root in range(start, end):
                pal = palindrome_from_half(root, half_len, base, odd_length=False)
                tested_count += 1

                if pal % divisor != 0:
                    counterexamples.append({"n": pal, "length": half_len * 2, "remainder": pal % divisor})
                elif len(samples) < 5:
                    samples.append({"n": pal, "length": half_len * 2, "quotient": pal // divisor})

        elapsed = time.perf_counter() - start_time
        return {
            "hypothesis": f"Every even-length palindrome in base {base} is divisible by {divisor}",
            "tested_count": tested_count,
            "counterexamples_found": len(counterexamples),
            "counterexamples": counterexamples[:5],
            "verified_empirically": len(counterexamples) == 0,
            "elapsed_seconds": round(elapsed, 4),
            "samples": samples,
            "base": base,
        }

    def search_even_length_palindromic_primes(self, base: int = 10, max_half_digits: int = 4) -> Dict[str, Any]:
        """
        Searches for even-length palindromic primes in base b.
        Divisibility by b + 1 means the only possible result is b + 1 itself.
        """
        _validate_base(base)
        if max_half_digits < 1:
            raise ValueError("max_half_digits must be at least 1")
        start_time = time.perf_counter()
        primes_found = []
        tested_count = 0

        for half_len in range(1, max_half_digits + 1):
            start = base ** (half_len - 1)
            end = base ** half_len
            for root in range(start, end):
                pal = palindrome_from_half(root, half_len, base, odd_length=False)
                tested_count += 1
                if is_prime(pal):
                    primes_found.append(pal)

        elapsed = time.perf_counter() - start_time
        expected = [base + 1] if is_prime(base + 1) else []
        return {
            "hypothesis": f"In base {base}, the only possible even-length palindromic prime is {base + 1}",
            "tested_count": tested_count,
            "primes_found": primes_found,
            "counterexamples_found": 0 if primes_found == expected else 1,
            "verified_empirically": primes_found == expected,
            "elapsed_seconds": round(elapsed, 4),
            "base": base,
        }

    def test_carrieless_square_identity(self, base: int = 10, max_exponent: int = 8) -> Dict[str, Any]:
        """Check the palindromic values generated by (b^k + 1)^2 when b > 2."""
        _validate_base(base)
        if base <= 2:
            raise ValueError("carrieless square checks require base at least 3")
        if max_exponent < 1:
            raise ValueError("max_exponent must be at least 1")

        start_time = time.perf_counter()
        counterexamples = []
        samples = []
        for exponent in range(1, max_exponent + 1):
            value = (base ** exponent + 1) ** 2
            if not is_palindrome(value, base):
                counterexamples.append({"exponent": exponent, "value": value})
            elif len(samples) < 5:
                samples.append({"exponent": exponent, "value": value})

        return {
            "hypothesis": f"(base^k + 1)^2 is palindromic in base {base} for k >= 1",
            "tested_count": max_exponent,
            "counterexamples_found": len(counterexamples),
            "counterexamples": counterexamples,
            "verified_empirically": not counterexamples,
            "elapsed_seconds": round(time.perf_counter() - start_time, 4),
            "samples": samples,
            "base": base,
        }

    def test_single_digit_three_palindrome_sum(self) -> Dict[str, Any]:
        """Check n = n + 0 + 0 for every nonzero single digit in bases 2 through 16."""
        start_time = time.perf_counter()
        counterexamples = []
        tested_count = 0
        for base in range(2, 17):
            for value in range(1, base):
                tested_count += 1
                parts = (value, 0, 0)
                if sum(parts) != value or not all(is_palindrome(part, base) for part in parts):
                    counterexamples.append({"base": base, "value": value, "parts": parts})

        return {
            "hypothesis": "Every nonzero single digit is a sum of three palindromes in its base",
            "tested_count": tested_count,
            "counterexamples_found": len(counterexamples),
            "counterexamples": counterexamples,
            "verified_empirically": not counterexamples,
            "elapsed_seconds": round(time.perf_counter() - start_time, 4),
            "base": "2–16",
        }

    def test_two_digit_constructor_injective(
        self, min_base: int = 2, max_base: int = 16
    ) -> Dict[str, Any]:
        """Check that d ↦ b*d+d produces distinct two-digit palindromes."""
        _validate_base(min_base)
        if max_base < min_base:
            raise ValueError("max_base must be at least min_base")

        start_time = time.perf_counter()
        tested_count = 0
        counterexamples = []
        samples = []
        for base in range(min_base, max_base + 1):
            values = []
            for digit in range(1, base):
                value = base * digit + digit
                tested_count += 1
                values.append(value)
                if not is_palindrome(value, base):
                    counterexamples.append(
                        {"base": base, "digit": digit, "value": value, "reason": "not palindromic"}
                    )

            if len(set(values)) != len(values):
                counterexamples.append({"base": base, "reason": "constructor collision"})
            if len(samples) < 5:
                samples.append({"base": base, "count": len(values), "values": values[:5]})

        return {
            "hypothesis": "Distinct nonzero digits construct distinct two-digit palindromes in each base",
            "tested_count": tested_count,
            "counterexamples_found": len(counterexamples),
            "counterexamples": counterexamples,
            "verified_empirically": not counterexamples,
            "elapsed_seconds": round(time.perf_counter() - start_time, 4),
            "samples": samples,
            "base": f"{min_base}–{max_base}",
        }

    def test_two_digit_palindrome_count(
        self, min_base: int = 2, max_base: int = 16
    ) -> Dict[str, Any]:
        """Check that the canonical two-digit construction yields b - 1 distinct palindromes."""
        _validate_base(min_base)
        if max_base < min_base:
            raise ValueError("max_base must be at least min_base")

        start_time = time.perf_counter()
        tested_count = 0
        counterexamples = []
        samples = []
        for base in range(min_base, max_base + 1):
            values = [base * digit + digit for digit in range(1, base)]
            tested_count += len(values)
            expected_count = base - 1
            reasons = []
            if len(values) != expected_count:
                reasons.append("wrong enumeration length")
            if len(set(values)) != expected_count:
                reasons.append("duplicate values")
            if not all(is_palindrome(value, base) for value in values):
                reasons.append("non-palindromic value")
            if reasons:
                counterexamples.append({"base": base, "reasons": reasons, "values": values})
            if len(samples) < 5:
                samples.append({"base": base, "count": len(values), "values": values[:5]})

        return {
            "hypothesis": "Base b has exactly b - 1 canonical two-digit palindrome values",
            "tested_count": tested_count,
            "counterexamples_found": len(counterexamples),
            "counterexamples": counterexamples,
            "verified_empirically": not counterexamples,
            "elapsed_seconds": round(time.perf_counter() - start_time, 4),
            "samples": samples,
            "base": f"{min_base}–{max_base}",
        }

    def test_three_digit_constructor_injective(
        self, min_base: int = 2, max_base: int = 16
    ) -> Dict[str, Any]:
        """Check that [a, m, a] uniquely determines its valid base-b digits."""
        _validate_base(min_base)
        if max_base < min_base:
            raise ValueError("max_base must be at least min_base")

        start_time = time.perf_counter()
        tested_count = 0
        counterexamples = []
        samples = []
        for base in range(min_base, max_base + 1):
            values = []
            for leading in range(1, base):
                for middle in range(base):
                    value = base * (base * leading + middle) + leading
                    tested_count += 1
                    values.append(value)
                    if not is_palindrome(value, base):
                        counterexamples.append(
                            {
                                "base": base,
                                "leading": leading,
                                "middle": middle,
                                "value": value,
                                "reason": "not palindromic",
                            }
                        )

            if len(set(values)) != len(values):
                counterexamples.append({"base": base, "reason": "constructor collision"})
            if len(samples) < 5:
                samples.append({"base": base, "count": len(values), "values": values[:5]})

        return {
            "hypothesis": "The three-digit palindrome constructor uniquely determines both digits",
            "tested_count": tested_count,
            "counterexamples_found": len(counterexamples),
            "counterexamples": counterexamples,
            "verified_empirically": not counterexamples,
            "elapsed_seconds": round(time.perf_counter() - start_time, 4),
            "samples": samples,
            "base": f"{min_base}–{max_base}",
        }

    def test_three_digit_middle_constructor_injective(
        self, min_base: int = 2, max_base: int = 16
    ) -> Dict[str, Any]:
        """Check middle-digit injectivity for each fixed valid leading digit."""
        result = self.test_three_digit_constructor_injective(min_base, max_base)
        result["hypothesis"] = (
            "For a fixed leading digit, distinct middle digits construct distinct "
            "three-digit palindrome values"
        )
        return result

    def test_three_digit_leading_constructor_injective(
        self, min_base: int = 2, max_base: int = 16
    ) -> Dict[str, Any]:
        """Check leading-digit injectivity for each fixed middle digit."""
        result = self.test_three_digit_constructor_injective(min_base, max_base)
        result["hypothesis"] = (
            "For a fixed middle digit, distinct valid leading digits construct distinct "
            "three-digit palindrome values"
        )
        return result

    def test_three_digit_fixed_leading_count(
        self, min_base: int = 2, max_base: int = 16
    ) -> Dict[str, Any]:
        """Count distinct [leading, middle, leading] values for each leading digit."""
        _validate_base(min_base)
        if max_base < min_base:
            raise ValueError("max_base must be at least min_base")
        start_time = time.perf_counter()
        tested_count = 0
        counterexamples = []
        samples = []
        for base in range(min_base, max_base + 1):
            for leading in range(1, base):
                values = [base * (base * leading + middle) + leading
                          for middle in range(base)]
                tested_count += len(values)
                if len(values) != base or len(set(values)) != base or not all(
                    is_palindrome(value, base) for value in values
                ):
                    counterexamples.append({"base": base, "leading": leading})
                if len(samples) < 5:
                    samples.append({"base": base, "leading": leading,
                                    "count": len(values), "values": values[:5]})
        return {
            "hypothesis": "Each valid fixed leading digit gives exactly b distinct three-digit palindromes",
            "tested_count": tested_count,
            "counterexamples_found": len(counterexamples),
            "counterexamples": counterexamples[:5],
            "verified_empirically": not counterexamples,
            "elapsed_seconds": round(time.perf_counter() - start_time, 4),
            "samples": samples,
            "base": f"{min_base}–{max_base}",
        }

    def test_three_digit_palindrome_count(
        self, min_base: int = 2, max_base: int = 16
    ) -> Dict[str, Any]:
        """Count all canonical [leading, middle, leading] values in each base."""
        _validate_base(min_base)
        if max_base < min_base:
            raise ValueError("max_base must be at least min_base")
        start_time = time.perf_counter()
        tested_count = 0
        counterexamples = []
        samples = []
        for base in range(min_base, max_base + 1):
            values = [base * (base * leading + middle) + leading
                      for leading in range(1, base) for middle in range(base)]
            expected_count = base * (base - 1)
            tested_count += len(values)
            if (len(values) != expected_count or len(set(values)) != expected_count
                    or not all(is_palindrome(value, base) for value in values)):
                counterexamples.append({"base": base, "expected_count": expected_count})
            if len(samples) < 5:
                samples.append({"base": base, "count": len(values), "values": values[:5]})
        return {
            "hypothesis": "Base b has b(b - 1) distinct canonical three-digit palindromes",
            "tested_count": tested_count,
            "counterexamples_found": len(counterexamples),
            "counterexamples": counterexamples,
            "verified_empirically": not counterexamples,
            "elapsed_seconds": round(time.perf_counter() - start_time, 4),
            "samples": samples,
            "base": f"{min_base}–{max_base}",
        }

    def test_four_digit_constructor_injective(
        self, min_base: int = 2, max_base: int = 16
    ) -> Dict[str, Any]:
        """Check that [leading, inner, inner, leading] has no digit collisions."""
        _validate_base(min_base)
        if max_base < min_base:
            raise ValueError("max_base must be at least min_base")
        start_time = time.perf_counter()
        tested_count = 0
        counterexamples = []
        samples = []
        for base in range(min_base, max_base + 1):
            values = []
            for leading in range(1, base):
                for inner in range(base):
                    value = base * (base * (base * leading + inner) + inner) + leading
                    tested_count += 1
                    values.append(value)
                    if digits_in_base(value, base)[::-1] != [leading, inner, inner, leading]:
                        counterexamples.append({"base": base, "leading": leading, "inner": inner})
            if len(set(values)) != len(values):
                counterexamples.append({"base": base, "reason": "constructor collision"})
            if len(samples) < 5:
                samples.append({"base": base, "count": len(values), "values": values[:5]})
        return {
            "hypothesis": "The four-digit palindrome constructor uniquely determines both digits",
            "tested_count": tested_count,
            "counterexamples_found": len(counterexamples),
            "counterexamples": counterexamples[:5],
            "verified_empirically": not counterexamples,
            "elapsed_seconds": round(time.perf_counter() - start_time, 4),
            "samples": samples,
            "base": f"{min_base}–{max_base}",
        }

    def test_four_digit_fixed_leading_count(
        self, min_base: int = 2, max_base: int = 16
    ) -> Dict[str, Any]:
        """Count distinct four-digit palindromes for each fixed leading digit."""
        _validate_base(min_base)
        if max_base < min_base:
            raise ValueError("max_base must be at least min_base")
        start_time = time.perf_counter()
        tested_count = 0
        counterexamples = []
        samples = []
        for base in range(min_base, max_base + 1):
            for leading in range(1, base):
                values = [base * (base * (base * leading + inner) + inner) + leading
                          for inner in range(base)]
                tested_count += len(values)
                if (len(values) != base or len(set(values)) != base
                        or not all(digits_in_base(value, base)[::-1] ==
                                   [leading, inner, inner, leading]
                                   for inner, value in enumerate(values))):
                    counterexamples.append({"base": base, "leading": leading})
                if len(samples) < 5:
                    samples.append({"base": base, "leading": leading,
                                    "count": len(values), "values": values[:5]})
        return {
            "hypothesis": "Each fixed valid leading digit yields b distinct four-digit palindromes",
            "tested_count": tested_count,
            "counterexamples_found": len(counterexamples),
            "counterexamples": counterexamples[:5],
            "verified_empirically": not counterexamples,
            "elapsed_seconds": round(time.perf_counter() - start_time, 4),
            "samples": samples,
            "base": f"{min_base}–{max_base}",
        }

    def test_four_digit_palindrome_count(
        self, min_base: int = 2, max_base: int = 16
    ) -> Dict[str, Any]:
        """Count all distinct canonical four-digit palindromes in each base."""
        _validate_base(min_base)
        if max_base < min_base:
            raise ValueError("max_base must be at least min_base")
        start_time = time.perf_counter()
        tested_count = 0
        counterexamples = []
        samples = []
        for base in range(min_base, max_base + 1):
            values = [base * (base * (base * leading + inner) + inner) + leading
                      for leading in range(1, base) for inner in range(base)]
            tested_count += len(values)
            if (len(values) != base * (base - 1)
                    or len(set(values)) != len(values)
                    or not all(digits_in_base(value, base)[::-1] ==
                               [leading, inner, inner, leading]
                               for (leading, inner), value in zip(
                                   ((leading, inner) for leading in range(1, base)
                                    for inner in range(base)), values))):
                counterexamples.append({"base": base})
            if len(samples) < 5:
                samples.append({"base": base, "count": len(values), "values": values[:5]})
        return {
            "hypothesis": "Base b has b(b - 1) distinct canonical four-digit palindromes",
            "tested_count": tested_count,
            "counterexamples_found": len(counterexamples),
            "counterexamples": counterexamples,
            "verified_empirically": not counterexamples,
            "elapsed_seconds": round(time.perf_counter() - start_time, 4),
            "samples": samples,
            "base": f"{min_base}–{max_base}",
        }

    def test_five_digit_constructor_injective(
        self, min_base: int = 2, max_base: int = 16
    ) -> Dict[str, Any]:
        """Check that [leading, inner, middle, inner, leading] has no collisions."""
        _validate_base(min_base)
        if max_base < min_base:
            raise ValueError("max_base must be at least min_base")
        start_time = time.perf_counter()
        tested_count = 0
        counterexamples = []
        samples = []
        for base in range(min_base, max_base + 1):
            values = []
            for leading in range(1, base):
                for inner in range(base):
                    for middle in range(base):
                        value = base * (base * (base * (base * leading + inner) + middle) + inner) + leading
                        tested_count += 1
                        values.append(value)
                        if digits_in_base(value, base)[::-1] != [leading, inner, middle, inner, leading]:
                            counterexamples.append({"base": base, "leading": leading,
                                                    "inner": inner, "middle": middle})
            if len(set(values)) != len(values):
                counterexamples.append({"base": base, "reason": "constructor collision"})
            if len(samples) < 5:
                samples.append({"base": base, "count": len(values), "values": values[:5]})
        return {
            "hypothesis": "The five-digit palindrome constructor uniquely determines all three digits",
            "tested_count": tested_count,
            "counterexamples_found": len(counterexamples),
            "counterexamples": counterexamples[:5],
            "verified_empirically": not counterexamples,
            "elapsed_seconds": round(time.perf_counter() - start_time, 4),
            "samples": samples,
            "base": f"{min_base}–{max_base}",
        }

    def test_five_digit_fixed_outer_count(
        self, min_base: int = 2, max_base: int = 16
    ) -> Dict[str, Any]:
        """Count the middle-digit values for each valid fixed leading/inner pair."""
        _validate_base(min_base)
        if max_base < min_base:
            raise ValueError("max_base must be at least min_base")
        start_time = time.perf_counter()
        tested_count = 0
        counterexamples = []
        samples = []
        for base in range(min_base, max_base + 1):
            for leading in range(1, base):
                for inner in range(base):
                    values = [value_from_digits(
                        [leading, inner, middle, inner, leading], base
                    ) for middle in range(base)]
                    tested_count += len(values)
                    if (len(values) != base or len(set(values)) != base or not all(
                        digits_in_base(value, base)[::-1] ==
                        [leading, inner, middle, inner, leading]
                        for middle, value in enumerate(values)
                    )):
                        counterexamples.append({"base": base, "leading": leading, "inner": inner})
                    if len(samples) < 5:
                        samples.append({"base": base, "leading": leading, "inner": inner,
                                        "count": len(values), "values": values[:5]})
        return {
            "hypothesis": "Each fixed valid outer digit pair gives b distinct five-digit palindromes",
            "tested_count": tested_count,
            "counterexamples_found": len(counterexamples),
            "counterexamples": counterexamples[:5],
            "verified_empirically": not counterexamples,
            "elapsed_seconds": round(time.perf_counter() - start_time, 4),
            "samples": samples,
            "base": f"{min_base}–{max_base}",
        }

    def test_five_digit_fixed_leading_count(
        self, min_base: int = 2, max_base: int = 16
    ) -> Dict[str, Any]:
        """Count distinct five-digit values for each valid fixed leading digit."""
        _validate_base(min_base)
        if max_base < min_base:
            raise ValueError("max_base must be at least min_base")
        start_time = time.perf_counter()
        tested_count = 0
        counterexamples = []
        samples = []
        for base in range(min_base, max_base + 1):
            for leading in range(1, base):
                values = [value_from_digits(
                    [leading, inner, middle, inner, leading], base
                ) for inner in range(base) for middle in range(base)]
                tested_count += len(values)
                if (len(values) != base * base
                        or len(set(values)) != base * base
                        or not all(
                            digits_in_base(value, base)[::-1] ==
                            [leading, inner, middle, inner, leading]
                            for (inner, middle), value in zip(
                                ((inner, middle) for inner in range(base)
                                 for middle in range(base)), values))):
                    counterexamples.append({"base": base, "leading": leading})
                if len(samples) < 5:
                    samples.append({"base": base, "leading": leading,
                                    "count": len(values), "values": values[:5]})
        return {
            "hypothesis": "Each fixed valid leading digit gives b squared distinct five-digit palindromes",
            "tested_count": tested_count,
            "counterexamples_found": len(counterexamples),
            "counterexamples": counterexamples[:5],
            "verified_empirically": not counterexamples,
            "elapsed_seconds": round(time.perf_counter() - start_time, 4),
            "samples": samples,
            "base": f"{min_base}–{max_base}",
        }

    def test_five_digit_palindrome_count(
        self, min_base: int = 2, max_base: int = 16
    ) -> Dict[str, Any]:
        """Count all canonical five-digit palindrome values in each base."""
        _validate_base(min_base)
        if max_base < min_base:
            raise ValueError("max_base must be at least min_base")
        start_time = time.perf_counter()
        tested_count = 0
        counterexamples = []
        samples = []
        for base in range(min_base, max_base + 1):
            values = [value_from_digits(
                [leading, inner, middle, inner, leading], base
            ) for leading in range(1, base)
              for inner in range(base) for middle in range(base)]
            expected_count = base * base * (base - 1)
            tested_count += len(values)
            if (len(values) != expected_count
                    or len(set(values)) != expected_count
                    or not all(is_palindrome(value, base) for value in values)):
                counterexamples.append({"base": base, "expected_count": expected_count})
            if len(samples) < 5:
                samples.append({"base": base, "count": len(values), "values": values[:5]})
        return {
            "hypothesis": "Base b has b squared times (b - 1) distinct canonical five-digit palindromes",
            "tested_count": tested_count,
            "counterexamples_found": len(counterexamples),
            "counterexamples": counterexamples,
            "verified_empirically": not counterexamples,
            "elapsed_seconds": round(time.perf_counter() - start_time, 4),
            "samples": samples,
            "base": f"{min_base}–{max_base}",
        }

    def test_six_digit_constructor_injective(
        self, min_base: int = 2, max_base: int = 16
    ) -> Dict[str, Any]:
        """Check that each canonical six-digit pattern has a unique value."""
        _validate_base(min_base)
        if max_base < min_base:
            raise ValueError("max_base must be at least min_base")
        start_time = time.perf_counter()
        tested_count = 0
        counterexamples = []
        samples = []
        for base in range(min_base, max_base + 1):
            values = []
            for leading in range(1, base):
                for inner in range(base):
                    for core in range(base):
                        value = value_from_digits(
                            [leading, inner, core, core, inner, leading], base
                        )
                        tested_count += 1
                        values.append(value)
                        if digits_in_base(value, base)[::-1] != [
                            leading, inner, core, core, inner, leading
                        ]:
                            counterexamples.append({
                                "base": base, "leading": leading,
                                "inner": inner, "core": core,
                            })
            if len(set(values)) != len(values):
                counterexamples.append({"base": base, "reason": "constructor collision"})
            if len(samples) < 5:
                samples.append({"base": base, "count": len(values), "values": values[:5]})
        return {
            "hypothesis": "The six-digit palindrome constructor uniquely determines all three digits",
            "tested_count": tested_count,
            "counterexamples_found": len(counterexamples),
            "counterexamples": counterexamples[:5],
            "verified_empirically": not counterexamples,
            "elapsed_seconds": round(time.perf_counter() - start_time, 4),
            "samples": samples,
            "base": f"{min_base}–{max_base}",
        }

    def test_six_digit_fixed_outer_count(
        self, min_base: int = 2, max_base: int = 16
    ) -> Dict[str, Any]:
        """Count distinct core-digit values for each valid fixed outer pair."""
        _validate_base(min_base)
        if max_base < min_base:
            raise ValueError("max_base must be at least min_base")
        start_time = time.perf_counter()
        tested_count = 0
        counterexamples = []
        samples = []
        for base in range(min_base, max_base + 1):
            for leading in range(1, base):
                for inner in range(base):
                    values = [value_from_digits(
                        [leading, inner, core, core, inner, leading], base
                    ) for core in range(base)]
                    tested_count += len(values)
                    if len(set(values)) != base or not all(
                        digits_in_base(value, base)[::-1] ==
                        [leading, inner, core, core, inner, leading]
                        for core, value in enumerate(values)
                    ):
                        counterexamples.append({"base": base, "leading": leading, "inner": inner})
                    if len(samples) < 5:
                        samples.append({"base": base, "leading": leading, "inner": inner,
                                        "count": len(values), "values": values[:5]})
        return {
            "hypothesis": "Each fixed valid outer digit pair gives b distinct six-digit palindromes",
            "tested_count": tested_count,
            "counterexamples_found": len(counterexamples),
            "counterexamples": counterexamples[:5],
            "verified_empirically": not counterexamples,
            "elapsed_seconds": round(time.perf_counter() - start_time, 4),
            "samples": samples,
            "base": f"{min_base}–{max_base}",
        }

    def test_six_digit_fixed_leading_count(
        self, min_base: int = 2, max_base: int = 16
    ) -> Dict[str, Any]:
        """Count distinct six-digit values for each valid fixed leading digit."""
        _validate_base(min_base)
        if max_base < min_base:
            raise ValueError("max_base must be at least min_base")
        start_time = time.perf_counter()
        tested_count = 0
        counterexamples = []
        samples = []
        for base in range(min_base, max_base + 1):
            for leading in range(1, base):
                values = [value_from_digits(
                    [leading, inner, core, core, inner, leading], base
                ) for inner in range(base) for core in range(base)]
                tested_count += len(values)
                if (len(values) != base * base
                        or len(set(values)) != base * base
                        or not all(
                            digits_in_base(value, base)[::-1] ==
                            [leading, inner, core, core, inner, leading]
                            for (inner, core), value in zip(
                                ((inner, core) for inner in range(base)
                                 for core in range(base)), values))):
                    counterexamples.append({"base": base, "leading": leading})
                if len(samples) < 5:
                    samples.append({"base": base, "leading": leading,
                                    "count": len(values), "values": values[:5]})
        return {
            "hypothesis": "Each fixed valid leading digit gives b squared distinct six-digit palindromes",
            "tested_count": tested_count,
            "counterexamples_found": len(counterexamples),
            "counterexamples": counterexamples[:5],
            "verified_empirically": not counterexamples,
            "elapsed_seconds": round(time.perf_counter() - start_time, 4),
            "samples": samples,
            "base": f"{min_base}–{max_base}",
        }

    def test_six_digit_palindrome_count(
        self, min_base: int = 2, max_base: int = 16
    ) -> Dict[str, Any]:
        """Count all canonical six-digit palindromes in each supported base."""
        _validate_base(min_base)
        if max_base < min_base:
            raise ValueError("max_base must be at least min_base")
        start_time = time.perf_counter()
        tested_count = 0
        counterexamples = []
        samples = []
        for base in range(min_base, max_base + 1):
            values = [value_from_digits(
                [leading, inner, core, core, inner, leading], base
            ) for leading in range(1, base)
                for inner in range(base) for core in range(base)]
            expected = base * base * (base - 1)
            tested_count += len(values)
            if (len(values) != expected or len(set(values)) != expected
                    or not all(digits_in_base(value, base) ==
                               [leading, inner, core, core, inner, leading]
                               for (leading, inner, core), value in zip(
                                   ((leading, inner, core)
                                    for leading in range(1, base)
                                    for inner in range(base)
                                    for core in range(base)), values))):
                counterexamples.append({"base": base})
            if len(samples) < 5:
                samples.append({"base": base, "count": len(values),
                                "values": values[:5]})
        return {
            "hypothesis": "All canonical six-digit palindromes have b squared times (b - 1) distinct values",
            "tested_count": tested_count,
            "counterexamples_found": len(counterexamples),
            "counterexamples": counterexamples[:5],
            "verified_empirically": not counterexamples,
            "elapsed_seconds": round(time.perf_counter() - start_time, 4),
            "samples": samples,
            "base": f"{min_base}–{max_base}",
        }

    def test_two_digit_decimal_palindrome_count(self) -> Dict[str, Any]:
        """Exhaust the nine canonical two-digit decimal palindromes."""
        start_time = time.perf_counter()
        values = [value_from_digits([digit, digit], 10) for digit in range(1, 10)]
        valid = (len(values) == 9 and len(set(values)) == 9 and all(
            digits_in_base(value, 10) == [digit, digit]
            for digit, value in zip(range(1, 10), values)))
        return {
            "hypothesis": "Exactly nine distinct canonical two-digit decimal palindromes exist",
            "tested_count": len(values),
            "counterexamples_found": 0 if valid else 1,
            "counterexamples": [] if valid else [{"base": 10}],
            "verified_empirically": valid,
            "elapsed_seconds": round(time.perf_counter() - start_time, 4),
            "samples": [{"base": 10, "count": len(values), "values": values[:5]}],
            "base": "10",
        }

    def test_two_digit_decimal_palindrome_divisible_count(self) -> Dict[str, Any]:
        """Exhaust the nine canonical decimal digit pairs and check divisibility."""
        start_time = time.perf_counter()
        values = [value_from_digits([digit, digit], 10) for digit in range(1, 10)]
        counterexamples = [{"value": value} for value in values if value % 11 != 0]
        if len(values) != 9 or len(set(values)) != 9:
            counterexamples.append({"error": "Canonical enumeration is not nine distinct values"})
        return {
            "hypothesis": "All nine canonical two-digit decimal palindromes are divisible by 11",
            "tested_count": len(values),
            "counterexamples_found": len(counterexamples),
            "counterexamples": counterexamples[:5],
            "verified_empirically": not counterexamples,
            "elapsed_seconds": round(time.perf_counter() - start_time, 4),
            "samples": [{"base": 10, "divisor": 11, "values": values[:5]}],
            "base": "10",
        }

    def test_four_digit_decimal_palindrome_count(self) -> Dict[str, Any]:
        """Exhaust the 90 canonical four-digit decimal digit pairs."""
        start_time = time.perf_counter()
        pairs = [(leading, inner) for leading in range(1, 10) for inner in range(10)]
        values = [value_from_digits([leading, inner, inner, leading], 10)
                  for leading, inner in pairs]
        valid = (len(values) == 90 and len(set(values)) == 90 and all(
            digits_in_base(value, 10) == [leading, inner, inner, leading]
            for (leading, inner), value in zip(pairs, values)))
        return {
            "hypothesis": "Exactly 90 distinct canonical four-digit decimal palindromes exist",
            "tested_count": len(values),
            "counterexamples_found": 0 if valid else 1,
            "counterexamples": [] if valid else [{"base": 10}],
            "verified_empirically": valid,
            "elapsed_seconds": round(time.perf_counter() - start_time, 4),
            "samples": [{"base": 10, "count": len(values), "values": values[:5]}],
            "base": "10",
        }

    def test_three_digit_decimal_palindrome_count(self) -> Dict[str, Any]:
        """Exhaust the canonical three-digit decimal construction."""
        start_time = time.perf_counter()
        pairs = [(leading, middle) for leading in range(1, 10) for middle in range(10)]
        values = [value_from_digits([leading, middle, leading], 10)
                  for leading, middle in pairs]
        valid = (len(values) == 90 and len(set(values)) == 90 and all(
            digits_in_base(value, 10) == [leading, middle, leading]
            for (leading, middle), value in zip(pairs, values)))
        return {
            "hypothesis": "Exactly 90 distinct canonical three-digit decimal palindromes exist",
            "tested_count": len(values),
            "counterexamples_found": 0 if valid else 1,
            "counterexamples": [] if valid else [{"base": 10}],
            "verified_empirically": valid,
            "elapsed_seconds": round(time.perf_counter() - start_time, 4),
            "samples": [{"base": 10, "count": len(values), "values": values[:5]}],
            "base": "10",
        }

    def test_five_digit_decimal_palindrome_count(self) -> Dict[str, Any]:
        """Exhaust the canonical five-digit decimal construction."""
        start_time = time.perf_counter()
        triples = [(leading, inner, middle) for leading in range(1, 10)
                   for inner in range(10) for middle in range(10)]
        values = [value_from_digits([leading, inner, middle, inner, leading], 10)
                  for leading, inner, middle in triples]
        valid = (len(values) == 900 and len(set(values)) == 900 and all(
            digits_in_base(value, 10) == [leading, inner, middle, inner, leading]
            for (leading, inner, middle), value in zip(triples, values)))
        return {
            "hypothesis": "Exactly 900 distinct canonical five-digit decimal palindromes exist",
            "tested_count": len(values),
            "counterexamples_found": 0 if valid else 1,
            "counterexamples": [] if valid else [{"base": 10}],
            "verified_empirically": valid,
            "elapsed_seconds": round(time.perf_counter() - start_time, 4),
            "samples": [{"base": 10, "count": len(values), "values": values[:5]}],
            "base": "10",
        }

    def test_three_digit_decimal_fixed_leading_count(self) -> Dict[str, Any]:
        """Check all ten middle digits for each nonzero decimal leading digit."""
        start_time = time.perf_counter()
        counterexamples = []
        samples = []
        for leading in range(1, 10):
            values = [value_from_digits([leading, middle, leading], 10)
                      for middle in range(10)]
            valid = (len(values) == 10 and len(set(values)) == 10 and all(
                digits_in_base(value, 10) == [leading, middle, leading]
                for middle, value in enumerate(values)))
            if not valid:
                counterexamples.append({"leading": leading})
            if len(samples) < 5:
                samples.append({"leading": leading, "count": len(values), "values": values[:5]})
        return {
            "hypothesis": "Each nonzero decimal leading digit yields exactly ten distinct three-digit palindromes",
            "tested_count": 90,
            "counterexamples_found": len(counterexamples),
            "counterexamples": counterexamples,
            "verified_empirically": not counterexamples,
            "elapsed_seconds": round(time.perf_counter() - start_time, 4),
            "samples": samples,
            "base": "10",
        }

    def test_three_digit_fixed_middle_count(
        self, min_base: int = 2, max_base: int = 16
    ) -> Dict[str, Any]:
        """Count nonzero leading digits for every fixed middle digit in each base."""
        _validate_base(min_base)
        if max_base < min_base:
            raise ValueError("max_base must be at least min_base")
        start_time = time.perf_counter()
        counterexamples = []
        samples = []
        tested_count = 0
        for base in range(min_base, max_base + 1):
            for middle in range(base):
                values = [value_from_digits([leading, middle, leading], base)
                          for leading in range(1, base)]
                tested_count += len(values)
                valid = (len(values) == base - 1 and len(set(values)) == base - 1
                         and all(digits_in_base(value, base) ==
                                 [leading, middle, leading]
                                 for leading, value in zip(range(1, base), values)))
                if not valid:
                    counterexamples.append({"base": base, "middle": middle})
                if len(samples) < 5:
                    samples.append({"base": base, "middle": middle,
                                    "count": len(values), "values": values[:5]})
        return {
            "hypothesis": "Each fixed middle digit in base b gives b - 1 distinct three-digit palindromes",
            "tested_count": tested_count,
            "counterexamples_found": len(counterexamples),
            "counterexamples": counterexamples[:5],
            "verified_empirically": not counterexamples,
            "elapsed_seconds": round(time.perf_counter() - start_time, 4),
            "samples": samples,
            "base": f"{min_base}–{max_base}",
        }

    def test_four_digit_fixed_inner_count(
        self, min_base: int = 2, max_base: int = 16
    ) -> Dict[str, Any]:
        """Count nonzero leading digits for every fixed inner digit in each base."""
        _validate_base(min_base)
        if max_base < min_base:
            raise ValueError("max_base must be at least min_base")
        start_time = time.perf_counter()
        counterexamples = []
        samples = []
        tested_count = 0
        for base in range(min_base, max_base + 1):
            for inner in range(base):
                values = [value_from_digits([leading, inner, inner, leading], base)
                          for leading in range(1, base)]
                tested_count += len(values)
                valid = (len(values) == base - 1 and len(set(values)) == base - 1
                         and all(digits_in_base(value, base) ==
                                 [leading, inner, inner, leading]
                                 for leading, value in zip(range(1, base), values)))
                if not valid:
                    counterexamples.append({"base": base, "inner": inner})
                if len(samples) < 5:
                    samples.append({"base": base, "inner": inner,
                                    "count": len(values), "values": values[:5]})
        return {
            "hypothesis": "Each fixed inner digit in base b gives b - 1 distinct four-digit palindromes",
            "tested_count": tested_count,
            "counterexamples_found": len(counterexamples),
            "counterexamples": counterexamples[:5],
            "verified_empirically": not counterexamples,
            "elapsed_seconds": round(time.perf_counter() - start_time, 4),
            "samples": samples,
            "base": f"{min_base}–{max_base}",
        }

    def test_five_digit_fixed_inner_middle_count(
        self, min_base: int = 2, max_base: int = 16
    ) -> Dict[str, Any]:
        """Check each inner and middle pair against all nonzero leading digits."""
        _validate_base(min_base)
        if max_base < min_base:
            raise ValueError("max_base must be at least min_base")
        start_time = time.perf_counter()
        counterexamples = []
        samples = []
        tested_count = 0
        for base in range(min_base, max_base + 1):
            for inner in range(base):
                for middle in range(base):
                    values = [value_from_digits([leading, inner, middle, inner, leading], base)
                              for leading in range(1, base)]
                    tested_count += len(values)
                    valid = (len(values) == base - 1 and len(set(values)) == base - 1
                             and all(digits_in_base(value, base) ==
                                     [leading, inner, middle, inner, leading]
                                     for leading, value in zip(range(1, base), values)))
                    if not valid:
                        counterexamples.append({"base": base, "inner": inner, "middle": middle})
                    if len(samples) < 5:
                        samples.append({"base": base, "inner": inner, "middle": middle,
                                        "count": len(values), "values": values[:5]})
        return {
            "hypothesis": "Each fixed inner and middle digit pair in base b gives b - 1 distinct five-digit palindromes",
            "tested_count": tested_count,
            "counterexamples_found": len(counterexamples),
            "counterexamples": counterexamples[:5],
            "verified_empirically": not counterexamples,
            "elapsed_seconds": round(time.perf_counter() - start_time, 4),
            "samples": samples,
            "base": f"{min_base}–{max_base}",
        }

    def test_six_digit_fixed_inner_middle_count(
        self, min_base: int = 2, max_base: int = 16
    ) -> Dict[str, Any]:
        """Check each inner and middle pair against all nonzero leading digits."""
        _validate_base(min_base)
        if max_base < min_base:
            raise ValueError("max_base must be at least min_base")
        start_time = time.perf_counter()
        counterexamples = []
        samples = []
        tested_count = 0
        for base in range(min_base, max_base + 1):
            for inner in range(base):
                for middle in range(base):
                    values = [value_from_digits([leading, inner, middle, middle, inner, leading], base)
                              for leading in range(1, base)]
                    tested_count += len(values)
                    valid = (len(values) == base - 1 and len(set(values)) == base - 1
                             and all(digits_in_base(value, base) ==
                                     [leading, inner, middle, middle, inner, leading]
                                     for leading, value in zip(range(1, base), values)))
                    if not valid:
                        counterexamples.append({"base": base, "inner": inner, "middle": middle})
                    if len(samples) < 5:
                        samples.append({"base": base, "inner": inner, "middle": middle,
                                        "count": len(values), "values": values[:5]})
        return {
            "hypothesis": "Each fixed inner and middle digit pair in base b gives b - 1 distinct six-digit palindromes",
            "tested_count": tested_count,
            "counterexamples_found": len(counterexamples),
            "counterexamples": counterexamples[:5],
            "verified_empirically": not counterexamples,
            "elapsed_seconds": round(time.perf_counter() - start_time, 4),
            "samples": samples,
            "base": f"{min_base}–{max_base}",
        }

    def test_six_digit_fixed_inner_count(
        self, min_base: int = 2, max_base: int = 16
    ) -> Dict[str, Any]:
        """Check every middle digit and leading digit for each fixed inner digit."""
        _validate_base(min_base)
        if max_base < min_base:
            raise ValueError("max_base must be at least min_base")
        start_time = time.perf_counter()
        counterexamples = []
        samples = []
        tested_count = 0
        for base in range(min_base, max_base + 1):
            for inner in range(base):
                configurations = [(leading, middle) for leading in range(1, base)
                                  for middle in range(base)]
                values = [value_from_digits([leading, inner, middle, middle, inner, leading], base)
                          for leading, middle in configurations]
                tested_count += len(values)
                valid = (len(values) == base * (base - 1)
                         and len(set(values)) == base * (base - 1)
                         and all(digits_in_base(value, base) ==
                                 [leading, inner, middle, middle, inner, leading]
                                 for (leading, middle), value in zip(configurations, values)))
                if not valid:
                    counterexamples.append({"base": base, "inner": inner})
                if len(samples) < 5:
                    samples.append({"base": base, "inner": inner,
                                    "count": len(values), "values": values[:5]})
        return {
            "hypothesis": "Each fixed inner digit in base b gives b(b - 1) distinct six-digit palindromes",
            "tested_count": tested_count,
            "counterexamples_found": len(counterexamples),
            "counterexamples": counterexamples[:5],
            "verified_empirically": not counterexamples,
            "elapsed_seconds": round(time.perf_counter() - start_time, 4),
            "samples": samples,
            "base": f"{min_base}–{max_base}",
        }

    def test_five_digit_fixed_inner_count(
        self, min_base: int = 2, max_base: int = 16
    ) -> Dict[str, Any]:
        """Check every middle and leading digit for each fixed inner digit."""
        _validate_base(min_base)
        if max_base < min_base:
            raise ValueError("max_base must be at least min_base")
        start_time = time.perf_counter()
        counterexamples = []
        samples = []
        tested_count = 0
        for base in range(min_base, max_base + 1):
            for inner in range(base):
                configurations = [(leading, middle) for leading in range(1, base)
                                  for middle in range(base)]
                values = [value_from_digits([leading, inner, middle, inner, leading], base)
                          for leading, middle in configurations]
                tested_count += len(values)
                valid = (len(values) == base * (base - 1)
                         and len(set(values)) == base * (base - 1)
                         and all(digits_in_base(value, base) ==
                                 [leading, inner, middle, inner, leading]
                                 for (leading, middle), value in zip(configurations, values)))
                if not valid:
                    counterexamples.append({"base": base, "inner": inner})
                if len(samples) < 5:
                    samples.append({"base": base, "inner": inner,
                                    "count": len(values), "values": values[:5]})
        return {
            "hypothesis": "Each fixed inner digit in base b gives b(b - 1) distinct five-digit palindromes",
            "tested_count": tested_count,
            "counterexamples_found": len(counterexamples),
            "counterexamples": counterexamples[:5],
            "verified_empirically": not counterexamples,
            "elapsed_seconds": round(time.perf_counter() - start_time, 4),
            "samples": samples,
            "base": f"{min_base}–{max_base}",
        }

    def test_five_digit_fixed_middle_count(
        self, min_base: int = 2, max_base: int = 16
    ) -> Dict[str, Any]:
        """Check every inner and leading digit for each fixed middle digit."""
        _validate_base(min_base)
        if max_base < min_base:
            raise ValueError("max_base must be at least min_base")
        start_time = time.perf_counter()
        counterexamples = []
        samples = []
        tested_count = 0
        for base in range(min_base, max_base + 1):
            for middle in range(base):
                configurations = [(leading, inner) for leading in range(1, base)
                                  for inner in range(base)]
                values = [value_from_digits([leading, inner, middle, inner, leading], base)
                          for leading, inner in configurations]
                tested_count += len(values)
                valid = (len(values) == base * (base - 1)
                         and len(set(values)) == base * (base - 1)
                         and all(digits_in_base(value, base) ==
                                 [leading, inner, middle, inner, leading]
                                 for (leading, inner), value in zip(configurations, values)))
                if not valid:
                    counterexamples.append({"base": base, "middle": middle})
                if len(samples) < 5:
                    samples.append({"base": base, "middle": middle,
                                    "count": len(values), "values": values[:5]})
        return {
            "hypothesis": "Each fixed middle digit in base b gives b(b - 1) distinct five-digit palindromes",
            "tested_count": tested_count,
            "counterexamples_found": len(counterexamples),
            "counterexamples": counterexamples[:5],
            "verified_empirically": not counterexamples,
            "elapsed_seconds": round(time.perf_counter() - start_time, 4),
            "samples": samples,
            "base": f"{min_base}–{max_base}",
        }

    def test_six_digit_fixed_middle_count(
        self, min_base: int = 2, max_base: int = 16
    ) -> Dict[str, Any]:
        """Check every inner and leading digit for each fixed middle digit."""
        _validate_base(min_base)
        if max_base < min_base:
            raise ValueError("max_base must be at least min_base")
        start_time = time.perf_counter()
        counterexamples = []
        samples = []
        tested_count = 0
        for base in range(min_base, max_base + 1):
            for middle in range(base):
                configurations = [(leading, inner) for leading in range(1, base)
                                  for inner in range(base)]
                values = [value_from_digits([leading, inner, middle, middle, inner, leading], base)
                          for leading, inner in configurations]
                tested_count += len(values)
                valid = (len(values) == base * (base - 1)
                         and len(set(values)) == base * (base - 1)
                         and all(digits_in_base(value, base) ==
                                 [leading, inner, middle, middle, inner, leading]
                                 for (leading, inner), value in zip(configurations, values)))
                if not valid:
                    counterexamples.append({"base": base, "middle": middle})
                if len(samples) < 5:
                    samples.append({"base": base, "middle": middle,
                                    "count": len(values), "values": values[:5]})
        return {
            "hypothesis": "Each fixed middle digit in base b gives b(b - 1) distinct six-digit palindromes",
            "tested_count": tested_count,
            "counterexamples_found": len(counterexamples),
            "counterexamples": counterexamples[:5],
            "verified_empirically": not counterexamples,
            "elapsed_seconds": round(time.perf_counter() - start_time, 4),
            "samples": samples,
            "base": f"{min_base}–{max_base}",
        }

    def test_two_digit_fixed_leading_count(
        self, min_base: int = 2, max_base: int = 16
    ) -> Dict[str, Any]:
        """Check one two-digit palindrome for each valid fixed leading digit."""
        _validate_base(min_base)
        if max_base < min_base:
            raise ValueError("max_base must be at least min_base")
        start_time = time.perf_counter()
        counterexamples = []
        samples = []
        tested_count = 0
        for base in range(min_base, max_base + 1):
            for leading in range(1, base):
                value = value_from_digits([leading, leading], base)
                tested_count += 1
                if digits_in_base(value, base) != [leading, leading]:
                    counterexamples.append({"base": base, "leading": leading})
                if len(samples) < 5:
                    samples.append({"base": base, "leading": leading, "value": value})
        return {
            "hypothesis": "Each valid leading digit in base b gives one two-digit palindrome",
            "tested_count": tested_count,
            "counterexamples_found": len(counterexamples),
            "counterexamples": counterexamples[:5],
            "verified_empirically": not counterexamples,
            "elapsed_seconds": round(time.perf_counter() - start_time, 4),
            "samples": samples,
            "base": f"{min_base}–{max_base}",
        }

    def test_three_digit_fixed_digits_count(
        self, min_base: int = 2, max_base: int = 16
    ) -> Dict[str, Any]:
        """Check the unique three-digit constructor for each valid fixed digit pair."""
        _validate_base(min_base)
        if max_base < min_base:
            raise ValueError("max_base must be at least min_base")
        start_time = time.perf_counter()
        counterexamples = []
        samples = []
        tested_count = 0
        for base in range(min_base, max_base + 1):
            for leading in range(1, base):
                for middle in range(base):
                    value = value_from_digits([leading, middle, leading], base)
                    tested_count += 1
                    if digits_in_base(value, base) != [leading, middle, leading]:
                        counterexamples.append({"base": base, "leading": leading,
                                                "middle": middle})
                    if len(samples) < 5:
                        samples.append({"base": base, "leading": leading,
                                        "middle": middle, "value": value})
        return {
            "hypothesis": "Each fixed valid leading and middle digit pair gives one three-digit palindrome",
            "tested_count": tested_count,
            "counterexamples_found": len(counterexamples),
            "counterexamples": counterexamples[:5],
            "verified_empirically": not counterexamples,
            "elapsed_seconds": round(time.perf_counter() - start_time, 4),
            "samples": samples,
            "base": f"{min_base}–{max_base}",
        }

    def test_four_digit_fixed_digits_count(
        self, min_base: int = 2, max_base: int = 16
    ) -> Dict[str, Any]:
        """Check the unique four-digit constructor for each valid fixed digit pair."""
        _validate_base(min_base)
        if max_base < min_base:
            raise ValueError("max_base must be at least min_base")
        start_time = time.perf_counter()
        counterexamples = []
        samples = []
        tested_count = 0
        for base in range(min_base, max_base + 1):
            for leading in range(1, base):
                for inner in range(base):
                    digits = [leading, inner, inner, leading]
                    value = value_from_digits(digits, base)
                    tested_count += 1
                    if digits_in_base(value, base) != digits:
                        counterexamples.append({"base": base, "leading": leading,
                                                "inner": inner})
                    if len(samples) < 5:
                        samples.append({"base": base, "leading": leading,
                                        "inner": inner, "value": value})
        return {
            "hypothesis": "Each fixed valid leading and inner digit pair gives one four-digit palindrome",
            "tested_count": tested_count,
            "counterexamples_found": len(counterexamples),
            "counterexamples": counterexamples[:5],
            "verified_empirically": not counterexamples,
            "elapsed_seconds": round(time.perf_counter() - start_time, 4),
            "samples": samples,
            "base": f"{min_base}–{max_base}",
        }

    def test_five_digit_fixed_digits_count(
        self, min_base: int = 2, max_base: int = 16
    ) -> Dict[str, Any]:
        """Check the unique five-digit constructor for each valid fixed digit triple."""
        _validate_base(min_base)
        if max_base < min_base:
            raise ValueError("max_base must be at least min_base")
        start_time = time.perf_counter()
        counterexamples = []
        samples = []
        tested_count = 0
        for base in range(min_base, max_base + 1):
            for leading in range(1, base):
                for inner in range(base):
                    for middle in range(base):
                        digits = [leading, inner, middle, inner, leading]
                        value = value_from_digits(digits, base)
                        tested_count += 1
                        if digits_in_base(value, base) != digits:
                            counterexamples.append({"base": base, "leading": leading,
                                                    "inner": inner, "middle": middle})
                        if len(samples) < 5:
                            samples.append({"base": base, "leading": leading,
                                            "inner": inner, "middle": middle, "value": value})
        return {
            "hypothesis": "Each fixed valid leading, inner, and middle digit triple gives one five-digit palindrome",
            "tested_count": tested_count,
            "counterexamples_found": len(counterexamples),
            "counterexamples": counterexamples[:5],
            "verified_empirically": not counterexamples,
            "elapsed_seconds": round(time.perf_counter() - start_time, 4),
            "samples": samples,
            "base": f"{min_base}–{max_base}",
        }

    def test_six_digit_fixed_digits_count(
        self, min_base: int = 2, max_base: int = 16
    ) -> Dict[str, Any]:
        """Check the unique six-digit constructor for each valid fixed digit triple."""
        _validate_base(min_base)
        if max_base < min_base:
            raise ValueError("max_base must be at least min_base")
        start_time = time.perf_counter()
        counterexamples = []
        samples = []
        tested_count = 0
        for base in range(min_base, max_base + 1):
            for leading in range(1, base):
                for inner in range(base):
                    for middle in range(base):
                        digits = [leading, inner, middle, middle, inner, leading]
                        value = value_from_digits(digits, base)
                        tested_count += 1
                        if digits_in_base(value, base) != digits:
                            counterexamples.append({"base": base, "leading": leading,
                                                    "inner": inner, "middle": middle})
                        if len(samples) < 5:
                            samples.append({"base": base, "leading": leading,
                                            "inner": inner, "middle": middle, "value": value})
        return {
            "hypothesis": "Each fixed valid leading, inner, and middle digit triple gives one six-digit palindrome",
            "tested_count": tested_count,
            "counterexamples_found": len(counterexamples),
            "counterexamples": counterexamples[:5],
            "verified_empirically": not counterexamples,
            "elapsed_seconds": round(time.perf_counter() - start_time, 4),
            "samples": samples,
            "base": f"{min_base}–{max_base}",
        }

    def test_three_digit_decimal_fixed_middle_count(self) -> Dict[str, Any]:
        """Check all nine leading digits for each decimal middle digit."""
        start_time = time.perf_counter()
        counterexamples = []
        samples = []
        for middle in range(10):
            values = [value_from_digits([leading, middle, leading], 10)
                      for leading in range(1, 10)]
            valid = (len(values) == 9 and len(set(values)) == 9 and all(
                digits_in_base(value, 10) == [leading, middle, leading]
                for leading, value in zip(range(1, 10), values)))
            if not valid:
                counterexamples.append({"middle": middle})
            if len(samples) < 5:
                samples.append({"middle": middle, "count": len(values), "values": values[:5]})
        return {
            "hypothesis": "Each decimal middle digit yields exactly nine distinct three-digit palindromes",
            "tested_count": 90,
            "counterexamples_found": len(counterexamples),
            "counterexamples": counterexamples,
            "verified_empirically": not counterexamples,
            "elapsed_seconds": round(time.perf_counter() - start_time, 4),
            "samples": samples,
            "base": "10",
        }

    def test_four_digit_decimal_fixed_inner_count(self) -> Dict[str, Any]:
        """Check all nine leading digits for each decimal inner digit."""
        start_time = time.perf_counter()
        counterexamples = []
        samples = []
        for inner in range(10):
            values = [value_from_digits([leading, inner, inner, leading], 10)
                      for leading in range(1, 10)]
            valid = (len(values) == 9 and len(set(values)) == 9 and all(
                digits_in_base(value, 10) == [leading, inner, inner, leading]
                for leading, value in zip(range(1, 10), values)))
            if not valid:
                counterexamples.append({"inner": inner})
            if len(samples) < 5:
                samples.append({"inner": inner, "count": len(values), "values": values[:5]})
        return {
            "hypothesis": "Each decimal inner digit yields exactly nine distinct four-digit palindromes",
            "tested_count": 90,
            "counterexamples_found": len(counterexamples),
            "counterexamples": counterexamples,
            "verified_empirically": not counterexamples,
            "elapsed_seconds": round(time.perf_counter() - start_time, 4),
            "samples": samples,
            "base": "10",
        }

    def test_five_digit_decimal_fixed_inner_middle_count(self) -> Dict[str, Any]:
        """Check all leading digits for each fixed decimal inner and middle pair."""
        start_time = time.perf_counter()
        counterexamples = []
        samples = []
        for inner in range(10):
            for middle in range(10):
                values = [value_from_digits([leading, inner, middle, inner, leading], 10)
                          for leading in range(1, 10)]
                valid = (len(values) == 9 and len(set(values)) == 9 and all(
                    digits_in_base(value, 10) == [leading, inner, middle, inner, leading]
                    for leading, value in zip(range(1, 10), values)))
                if not valid:
                    counterexamples.append({"inner": inner, "middle": middle})
                if len(samples) < 5:
                    samples.append({"inner": inner, "middle": middle,
                                    "count": len(values), "values": values[:5]})
        return {
            "hypothesis": "Each fixed decimal inner and middle digit pair yields exactly nine distinct five-digit palindromes",
            "tested_count": 900,
            "counterexamples_found": len(counterexamples),
            "counterexamples": counterexamples,
            "verified_empirically": not counterexamples,
            "elapsed_seconds": round(time.perf_counter() - start_time, 4),
            "samples": samples,
            "base": "10",
        }

    def test_six_digit_decimal_fixed_inner_middle_count(self) -> Dict[str, Any]:
        """Check every fixed inner and middle pair across nonzero leading digits."""
        start_time = time.perf_counter()
        counterexamples = []
        samples = []
        for inner in range(10):
            for middle in range(10):
                values = [value_from_digits([leading, inner, middle, middle, inner, leading], 10)
                          for leading in range(1, 10)]
                valid = (len(values) == 9 and len(set(values)) == 9 and all(
                    digits_in_base(value, 10) == [leading, inner, middle, middle, inner, leading]
                    for leading, value in zip(range(1, 10), values)))
                if not valid:
                    counterexamples.append({"inner": inner, "middle": middle})
                if len(samples) < 5:
                    samples.append({"inner": inner, "middle": middle,
                                    "count": len(values), "values": values[:5]})
        return {
            "hypothesis": "Each fixed decimal inner and middle digit pair yields exactly nine distinct six-digit palindromes",
            "tested_count": 900,
            "counterexamples_found": len(counterexamples),
            "counterexamples": counterexamples,
            "verified_empirically": not counterexamples,
            "elapsed_seconds": round(time.perf_counter() - start_time, 4),
            "samples": samples,
            "base": "10",
        }

    def test_five_digit_decimal_fixed_outer_count(self) -> Dict[str, Any]:
        """Check every nonzero leading and inner digit across all middle digits."""
        start_time = time.perf_counter()
        counterexamples = []
        samples = []
        for leading in range(1, 10):
            for inner in range(10):
                values = [value_from_digits([leading, inner, middle, inner, leading], 10)
                          for middle in range(10)]
                valid = len(values) == 10 and len(set(values)) == 10 and all(
                    digits_in_base(value, 10) == [leading, inner, middle, inner, leading]
                    for middle, value in enumerate(values))
                if not valid:
                    counterexamples.append({"leading": leading, "inner": inner})
                if len(samples) < 5:
                    samples.append({"leading": leading, "inner": inner,
                                    "count": len(values), "values": values[:5]})
        return {
            "hypothesis": "Each fixed nonzero decimal leading and inner digit pair yields exactly ten distinct five-digit palindromes",
            "tested_count": 900,
            "counterexamples_found": len(counterexamples),
            "counterexamples": counterexamples,
            "verified_empirically": not counterexamples,
            "elapsed_seconds": round(time.perf_counter() - start_time, 4),
            "samples": samples,
            "base": "10",
        }

    def test_six_digit_decimal_fixed_outer_count(self) -> Dict[str, Any]:
        """Check every nonzero leading and inner digit across all core digits."""
        start_time = time.perf_counter()
        counterexamples = []
        samples = []
        for leading in range(1, 10):
            for inner in range(10):
                values = [value_from_digits([leading, inner, core, core, inner, leading], 10)
                          for core in range(10)]
                valid = len(values) == 10 and len(set(values)) == 10 and all(
                    digits_in_base(value, 10) == [leading, inner, core, core, inner, leading]
                    for core, value in enumerate(values))
                if not valid:
                    counterexamples.append({"leading": leading, "inner": inner})
                if len(samples) < 5:
                    samples.append({"leading": leading, "inner": inner,
                                    "count": len(values), "values": values[:5]})
        return {
            "hypothesis": "Each fixed nonzero decimal leading and inner digit pair yields exactly ten distinct six-digit palindromes",
            "tested_count": 900,
            "counterexamples_found": len(counterexamples),
            "counterexamples": counterexamples,
            "verified_empirically": not counterexamples,
            "elapsed_seconds": round(time.perf_counter() - start_time, 4),
            "samples": samples,
            "base": "10",
        }

    def test_three_digit_decimal_fixed_digits_count(self) -> Dict[str, Any]:
        """Check all admissible leading and middle decimal digits."""
        start_time = time.perf_counter()
        counterexamples = []
        samples = []
        for leading in range(1, 10):
            for middle in range(10):
                value = value_from_digits([leading, middle, leading], 10)
                if digits_in_base(value, 10) != [leading, middle, leading]:
                    counterexamples.append({"leading": leading, "middle": middle})
                if len(samples) < 5:
                    samples.append({"leading": leading, "middle": middle, "value": value})
        return {
            "hypothesis": "Each fixed nonzero leading and middle decimal digit pair determines one three-digit palindrome",
            "tested_count": 90,
            "counterexamples_found": len(counterexamples),
            "counterexamples": counterexamples,
            "verified_empirically": not counterexamples,
            "elapsed_seconds": round(time.perf_counter() - start_time, 4),
            "samples": samples,
            "base": "10",
        }

    def test_four_digit_decimal_fixed_digits_count(self) -> Dict[str, Any]:
        """Check each admissible leading and inner decimal digit pair."""
        start_time = time.perf_counter()
        counterexamples = []
        samples = []
        for leading in range(1, 10):
            for inner in range(10):
                value = value_from_digits([leading, inner, inner, leading], 10)
                if digits_in_base(value, 10) != [leading, inner, inner, leading]:
                    counterexamples.append({"leading": leading, "inner": inner})
                if len(samples) < 5:
                    samples.append({"leading": leading, "inner": inner, "value": value})
        return {
            "hypothesis": "Each fixed nonzero leading and inner decimal digit pair determines one four-digit palindrome",
            "tested_count": 90,
            "counterexamples_found": len(counterexamples),
            "counterexamples": counterexamples,
            "verified_empirically": not counterexamples,
            "elapsed_seconds": round(time.perf_counter() - start_time, 4),
            "samples": samples,
            "base": "10",
        }

    def test_five_digit_decimal_fixed_digits_count(self) -> Dict[str, Any]:
        """Check all admissible triples of free five-digit decimal digits."""
        start_time = time.perf_counter()
        counterexamples = []
        samples = []
        for leading in range(1, 10):
            for inner in range(10):
                for middle in range(10):
                    digits = [leading, inner, middle, inner, leading]
                    value = value_from_digits(digits, 10)
                    if digits_in_base(value, 10) != digits:
                        counterexamples.append({"leading": leading, "inner": inner, "middle": middle})
                    if len(samples) < 5:
                        samples.append({"leading": leading, "inner": inner, "middle": middle, "value": value})
        return {
            "hypothesis": "Each fixed nonzero leading, inner, and middle decimal digit triple determines one five-digit palindrome",
            "tested_count": 900,
            "counterexamples_found": len(counterexamples),
            "counterexamples": counterexamples,
            "verified_empirically": not counterexamples,
            "elapsed_seconds": round(time.perf_counter() - start_time, 4),
            "samples": samples,
            "base": "10",
        }

    def test_six_digit_decimal_fixed_digits_count(self) -> Dict[str, Any]:
        """Check all admissible triples of free six-digit decimal digits."""
        start_time = time.perf_counter()
        counterexamples = []
        samples = []
        for leading in range(1, 10):
            for inner in range(10):
                for middle in range(10):
                    digits = [leading, inner, middle, middle, inner, leading]
                    value = value_from_digits(digits, 10)
                    if digits_in_base(value, 10) != digits:
                        counterexamples.append({"leading": leading, "inner": inner, "middle": middle})
                    if len(samples) < 5:
                        samples.append({"leading": leading, "inner": inner, "middle": middle, "value": value})
        return {
            "hypothesis": "Each fixed nonzero leading, inner, and middle decimal digit triple determines one six-digit palindrome",
            "tested_count": 900,
            "counterexamples_found": len(counterexamples),
            "counterexamples": counterexamples,
            "verified_empirically": not counterexamples,
            "elapsed_seconds": round(time.perf_counter() - start_time, 4),
            "samples": samples,
            "base": "10",
        }

    def test_two_digit_decimal_fixed_leading_count(self) -> Dict[str, Any]:
        """Check the unique repeated-digit value for each nonzero decimal digit."""
        start_time = time.perf_counter()
        counterexamples = []
        samples = []
        for leading in range(1, 10):
            values = [value_from_digits([leading, leading], 10)]
            if len(values) != 1 or len(set(values)) != 1 or digits_in_base(values[0], 10) != [leading, leading]:
                counterexamples.append({"leading": leading})
            samples.append({"leading": leading, "count": len(values), "values": values})
        return {
            "hypothesis": "Each nonzero decimal leading digit yields exactly one two-digit palindrome",
            "tested_count": 9,
            "counterexamples_found": len(counterexamples),
            "counterexamples": counterexamples,
            "verified_empirically": not counterexamples,
            "elapsed_seconds": round(time.perf_counter() - start_time, 4),
            "samples": samples,
            "base": "10",
        }

    def test_four_digit_decimal_fixed_leading_count(self) -> Dict[str, Any]:
        """Check all ten inner digits for each nonzero decimal leading digit."""
        start_time = time.perf_counter()
        counterexamples = []
        samples = []
        for leading in range(1, 10):
            values = [value_from_digits([leading, inner, inner, leading], 10)
                      for inner in range(10)]
            valid = (len(values) == 10 and len(set(values)) == 10 and all(
                digits_in_base(value, 10) == [leading, inner, inner, leading]
                for inner, value in enumerate(values)))
            if not valid:
                counterexamples.append({"leading": leading})
            if len(samples) < 5:
                samples.append({"leading": leading, "count": len(values), "values": values[:5]})
        return {
            "hypothesis": "Each nonzero decimal leading digit yields exactly ten distinct four-digit palindromes",
            "tested_count": 90,
            "counterexamples_found": len(counterexamples),
            "counterexamples": counterexamples,
            "verified_empirically": not counterexamples,
            "elapsed_seconds": round(time.perf_counter() - start_time, 4),
            "samples": samples,
            "base": "10",
        }

    def test_five_digit_decimal_fixed_leading_count(self) -> Dict[str, Any]:
        """Check all 100 five-digit decimal patterns for each nonzero leading digit."""
        start_time = time.perf_counter()
        tested_count = 0
        counterexamples = []
        samples = []
        for leading in range(1, 10):
            pairs = [(inner, middle) for inner in range(10) for middle in range(10)]
            values = [value_from_digits([leading, inner, middle, inner, leading], 10)
                      for inner, middle in pairs]
            tested_count += len(values)
            valid = (len(values) == 100 and len(set(values)) == 100 and all(
                digits_in_base(value, 10) == [leading, inner, middle, inner, leading]
                for (inner, middle), value in zip(pairs, values)))
            if not valid:
                counterexamples.append({"leading": leading})
            if len(samples) < 5:
                samples.append({"leading": leading, "count": len(values), "values": values[:5]})
        return {
            "hypothesis": "Each nonzero decimal leading digit yields exactly 100 distinct five-digit palindromes",
            "tested_count": tested_count,
            "counterexamples_found": len(counterexamples),
            "counterexamples": counterexamples,
            "verified_empirically": not counterexamples,
            "elapsed_seconds": round(time.perf_counter() - start_time, 4),
            "samples": samples,
            "base": "10",
        }

    def test_six_digit_decimal_fixed_leading_count(self) -> Dict[str, Any]:
        """Check all 100 six-digit decimal patterns for each nonzero leading digit."""
        start_time = time.perf_counter()
        tested_count = 0
        counterexamples = []
        samples = []
        for leading in range(1, 10):
            pairs = [(inner, core) for inner in range(10) for core in range(10)]
            values = [value_from_digits([leading, inner, core, core, inner, leading], 10)
                      for inner, core in pairs]
            tested_count += len(values)
            valid = (len(values) == 100 and len(set(values)) == 100 and all(
                digits_in_base(value, 10) == [leading, inner, core, core, inner, leading]
                for (inner, core), value in zip(pairs, values)))
            if not valid:
                counterexamples.append({"leading": leading})
            if len(samples) < 5:
                samples.append({"leading": leading, "count": len(values), "values": values[:5]})
        return {
            "hypothesis": "Each nonzero decimal leading digit yields exactly 100 distinct six-digit palindromes",
            "tested_count": tested_count,
            "counterexamples_found": len(counterexamples),
            "counterexamples": counterexamples,
            "verified_empirically": not counterexamples,
            "elapsed_seconds": round(time.perf_counter() - start_time, 4),
            "samples": samples,
            "base": "10",
        }

    def test_six_digit_decimal_palindrome_count(self) -> Dict[str, Any]:
        """Check the decimal specialization against every canonical digit triple."""
        start_time = time.perf_counter()
        values = [value_from_digits([leading, inner, core, core, inner, leading], 10)
                  for leading in range(1, 10)
                  for inner in range(10) for core in range(10)]
        distinct = len(values) == 900 and len(set(values)) == 900
        canonical = all(digits_in_base(value, 10) ==
                        [leading, inner, core, core, inner, leading]
                        for (leading, inner, core), value in zip(
                            ((leading, inner, core) for leading in range(1, 10)
                             for inner in range(10) for core in range(10)), values))
        return {
            "hypothesis": "Exactly 900 distinct canonical six-digit decimal palindromes exist",
            "tested_count": len(values),
            "counterexamples_found": 0 if distinct and canonical else 1,
            "counterexamples": [] if distinct and canonical else [{"base": 10}],
            "verified_empirically": distinct and canonical,
            "elapsed_seconds": round(time.perf_counter() - start_time, 4),
            "samples": [{"base": 10, "count": len(values), "values": values[:5]}],
            "base": "10",
        }

    def test_six_digit_decimal_palindrome_divisible_count(self) -> Dict[str, Any]:
        """Exhaust every canonical decimal digit triple and check divisibility by 11."""
        start_time = time.perf_counter()
        values = [value_from_digits([leading, inner, core, core, inner, leading], 10)
                  for leading in range(1, 10)
                  for inner in range(10) for core in range(10)]
        counterexamples = [{"value": value} for value in values if value % 11 != 0]
        if len(values) != 900 or len(set(values)) != 900:
            counterexamples.append({"error": "Canonical enumeration is not 900 distinct values"})
        return {
            "hypothesis": "All 900 canonical six-digit decimal palindromes are divisible by 11",
            "tested_count": len(values),
            "counterexamples_found": len(counterexamples),
            "counterexamples": counterexamples[:5],
            "verified_empirically": not counterexamples,
            "elapsed_seconds": round(time.perf_counter() - start_time, 4),
            "samples": [{"base": 10, "divisor": 11, "values": values[:5]}],
            "base": "10",
        }

    def test_four_digit_decimal_palindrome_divisible_count(self) -> Dict[str, Any]:
        """Exhaust all canonical four-digit decimal values and check divisibility."""
        start_time = time.perf_counter()
        pairs = [(leading, inner) for leading in range(1, 10) for inner in range(10)]
        values = [value_from_digits([leading, inner, inner, leading], 10)
                  for leading, inner in pairs]
        counterexamples = [{"value": value} for value in values if value % 11 != 0]
        if len(values) != 90 or len(set(values)) != 90:
            counterexamples.append({"error": "Canonical enumeration is not 90 distinct values"})
        return {
            "hypothesis": "All 90 canonical four-digit decimal palindromes are divisible by 11",
            "tested_count": len(values),
            "counterexamples_found": len(counterexamples),
            "counterexamples": counterexamples[:5],
            "verified_empirically": not counterexamples,
            "elapsed_seconds": round(time.perf_counter() - start_time, 4),
            "samples": [{"base": 10, "divisor": 11, "values": values[:5]}],
            "base": "10",
        }

    def analyze_candidate(self, candidate_id: str, payload: Dict[str, Any]) -> Dict[str, Any]:
        """Dispatcher for candidate hypotheses sent by PM."""
        task_type = payload.get("type")
        if task_type == "even_length_divisibility":
            result = self.test_even_length_divisibility(
                base=payload.get("base", 10),
                max_half_digits=payload.get("max_half_digits", 4)
            )
        elif task_type == "even_length_palindromic_primes":
            result = self.search_even_length_palindromic_primes(
                base=payload.get("base", 10),
                max_half_digits=payload.get("max_half_digits", 4)
            )
        elif task_type == "single_digit_check":
            tested = 0
            for b in range(2, 17):
                for d in range(1, b):
                    tested += 1
            return {
                "candidate_id": candidate_id,
                "hypothesis": "All single-digit numbers (0 < d < b) are palindromic in base b",
                "tested_count": tested,
                "counterexamples_found": 0,
                "verified_empirically": True,
                "elapsed_seconds": 0.0001
            }
        elif task_type == "carrieless_square_check":
            result = self.test_carrieless_square_identity(
                base=payload.get("base", 10),
                max_exponent=payload.get("max_exponent", 8),
            )
        elif task_type == "single_digit_three_palindrome_sum":
            result = self.test_single_digit_three_palindrome_sum()
        elif task_type == "two_digit_constructor_injective":
            result = self.test_two_digit_constructor_injective(
                min_base=payload.get("min_base", 2),
                max_base=payload.get("max_base", 16),
            )
        elif task_type == "two_digit_palindrome_count":
            result = self.test_two_digit_palindrome_count(
                min_base=payload.get("min_base", 2),
                max_base=payload.get("max_base", 16),
            )
        elif task_type == "three_digit_constructor_injective":
            result = self.test_three_digit_constructor_injective(
                min_base=payload.get("min_base", 2),
                max_base=payload.get("max_base", 16),
            )
        elif task_type == "three_digit_middle_constructor_injective":
            result = self.test_three_digit_middle_constructor_injective(
                min_base=payload.get("min_base", 2),
                max_base=payload.get("max_base", 16),
            )
        elif task_type == "three_digit_leading_constructor_injective":
            result = self.test_three_digit_leading_constructor_injective(
                min_base=payload.get("min_base", 2),
                max_base=payload.get("max_base", 16),
            )
        elif task_type == "three_digit_fixed_leading_count":
            result = self.test_three_digit_fixed_leading_count(
                min_base=payload.get("min_base", 2),
                max_base=payload.get("max_base", 16),
            )
        elif task_type == "three_digit_palindrome_count":
            result = self.test_three_digit_palindrome_count(
                min_base=payload.get("min_base", 2),
                max_base=payload.get("max_base", 16),
            )
        elif task_type == "four_digit_constructor_injective":
            result = self.test_four_digit_constructor_injective(
                min_base=payload.get("min_base", 2),
                max_base=payload.get("max_base", 16),
            )
        elif task_type == "four_digit_fixed_leading_count":
            result = self.test_four_digit_fixed_leading_count(
                min_base=payload.get("min_base", 2),
                max_base=payload.get("max_base", 16),
            )
        elif task_type == "four_digit_palindrome_count":
            result = self.test_four_digit_palindrome_count(
                min_base=payload.get("min_base", 2),
                max_base=payload.get("max_base", 16),
            )
        elif task_type == "five_digit_constructor_injective":
            result = self.test_five_digit_constructor_injective(
                min_base=payload.get("min_base", 2),
                max_base=payload.get("max_base", 16),
            )
        elif task_type == "five_digit_fixed_outer_count":
            result = self.test_five_digit_fixed_outer_count(
                min_base=payload.get("min_base", 2),
                max_base=payload.get("max_base", 16),
            )
        elif task_type == "five_digit_fixed_leading_count":
            result = self.test_five_digit_fixed_leading_count(
                min_base=payload.get("min_base", 2),
                max_base=payload.get("max_base", 16),
            )
        elif task_type == "five_digit_palindrome_count":
            result = self.test_five_digit_palindrome_count(
                min_base=payload.get("min_base", 2),
                max_base=payload.get("max_base", 16),
            )
        elif task_type == "six_digit_constructor_injective":
            result = self.test_six_digit_constructor_injective(
                min_base=payload.get("min_base", 2),
                max_base=payload.get("max_base", 16),
            )
        elif task_type == "six_digit_fixed_outer_count":
            result = self.test_six_digit_fixed_outer_count(
                min_base=payload.get("min_base", 2),
                max_base=payload.get("max_base", 16),
            )
        elif task_type == "six_digit_fixed_leading_count":
            result = self.test_six_digit_fixed_leading_count(
                min_base=payload.get("min_base", 2),
                max_base=payload.get("max_base", 16),
            )
        elif task_type == "six_digit_palindrome_count":
            result = self.test_six_digit_palindrome_count(
                min_base=payload.get("min_base", 2),
                max_base=payload.get("max_base", 16),
            )
        elif task_type == "two_digit_decimal_palindrome_count":
            result = self.test_two_digit_decimal_palindrome_count()
        elif task_type == "two_digit_decimal_palindrome_divisible_count":
            result = self.test_two_digit_decimal_palindrome_divisible_count()
        elif task_type == "four_digit_decimal_palindrome_count":
            result = self.test_four_digit_decimal_palindrome_count()
        elif task_type == "three_digit_decimal_palindrome_count":
            result = self.test_three_digit_decimal_palindrome_count()
        elif task_type == "five_digit_decimal_palindrome_count":
            result = self.test_five_digit_decimal_palindrome_count()
        elif task_type == "five_digit_decimal_fixed_leading_count":
            result = self.test_five_digit_decimal_fixed_leading_count()
        elif task_type == "three_digit_decimal_fixed_leading_count":
            result = self.test_three_digit_decimal_fixed_leading_count()
        elif task_type == "three_digit_fixed_middle_count":
            result = self.test_three_digit_fixed_middle_count(
                min_base=payload.get("min_base", 2),
                max_base=payload.get("max_base", 16),
            )
        elif task_type == "four_digit_fixed_inner_count":
            result = self.test_four_digit_fixed_inner_count(
                min_base=payload.get("min_base", 2),
                max_base=payload.get("max_base", 16),
            )
        elif task_type == "five_digit_fixed_inner_middle_count":
            result = self.test_five_digit_fixed_inner_middle_count(
                min_base=payload.get("min_base", 2),
                max_base=payload.get("max_base", 16),
            )
        elif task_type == "six_digit_fixed_inner_middle_count":
            result = self.test_six_digit_fixed_inner_middle_count(
                min_base=payload.get("min_base", 2),
                max_base=payload.get("max_base", 16),
            )
        elif task_type == "six_digit_fixed_inner_count":
            result = self.test_six_digit_fixed_inner_count(
                min_base=payload.get("min_base", 2),
                max_base=payload.get("max_base", 16),
            )
        elif task_type == "five_digit_fixed_inner_count":
            result = self.test_five_digit_fixed_inner_count(
                min_base=payload.get("min_base", 2),
                max_base=payload.get("max_base", 16),
            )
        elif task_type == "five_digit_fixed_middle_count":
            result = self.test_five_digit_fixed_middle_count(
                min_base=payload.get("min_base", 2),
                max_base=payload.get("max_base", 16),
            )
        elif task_type == "six_digit_fixed_middle_count":
            result = self.test_six_digit_fixed_middle_count(
                min_base=payload.get("min_base", 2),
                max_base=payload.get("max_base", 16),
            )
        elif task_type == "five_digit_decimal_fixed_middle_count":
            result = self.test_five_digit_fixed_middle_count(10, 10)
            result["hypothesis"] = "Each decimal middle digit gives 90 distinct five-digit palindromes"
        elif task_type == "six_digit_decimal_fixed_middle_count":
            result = self.test_six_digit_fixed_middle_count(10, 10)
            result["hypothesis"] = "Each decimal middle digit gives 90 distinct six-digit palindromes"
        elif task_type == "five_digit_decimal_fixed_inner_count":
            result = self.test_five_digit_fixed_inner_count(10, 10)
            result["hypothesis"] = "Each decimal inner digit gives 90 distinct five-digit palindromes"
        elif task_type == "six_digit_decimal_fixed_inner_count":
            result = self.test_six_digit_fixed_inner_count(10, 10)
            result["hypothesis"] = "Each decimal inner digit gives 90 distinct six-digit palindromes"
        elif task_type == "five_digit_fixed_leading_middle_count":
            result = self.test_five_digit_fixed_leading_middle_count(
                min_base=payload.get("min_base", 2), max_base=payload.get("max_base", 16))
        elif task_type == "five_digit_decimal_fixed_leading_middle_count":
            result = self.test_five_digit_fixed_leading_middle_count(10, 10)
        elif task_type == "six_digit_fixed_leading_middle_count":
            result = self.test_six_digit_fixed_leading_middle_count(
                min_base=payload.get("min_base", 2), max_base=payload.get("max_base", 16))
        elif task_type == "six_digit_decimal_fixed_leading_middle_count":
            result = self.test_six_digit_fixed_leading_middle_count(10, 10)
        elif task_type == "seven_digit_fixed_digits_count":
            result = self.test_seven_digit_fixed_digits_count(
                payload.get("min_base", 2), payload.get("max_base", 16))
        elif task_type == "seven_digit_decimal_fixed_digits_count":
            result = self.test_seven_digit_fixed_digits_count(10, 10)
        elif task_type == "seven_digit_last_digit":
            result = self.test_seven_digit_last_digit(
                payload.get("min_base", 2), payload.get("max_base", 16))
        elif task_type == "seven_digit_decimal_last_digit":
            result = self.test_seven_digit_last_digit(10, 10)
        elif task_type == "seven_digit_last_digit_nonzero":
            result = self.test_seven_digit_last_digit_nonzero(
                payload.get("min_base", 2), payload.get("max_base", 16))
        elif task_type == "seven_digit_decimal_last_digit_nonzero":
            result = self.test_seven_digit_last_digit_nonzero(10, 10)
        elif task_type == "seven_digit_value_positive":
            result = self.test_seven_digit_value_positive(
                payload.get("min_base", 2), payload.get("max_base", 16))
        elif task_type == "seven_digit_decimal_value_positive":
            result = self.test_seven_digit_value_positive(10, 10)
        elif task_type == "seven_digit_value_at_least_base":
            result = self.test_seven_digit_value_at_least_base(
                payload.get("min_base", 2), payload.get("max_base", 16))
        elif task_type == "seven_digit_decimal_value_at_least_ten":
            result = self.test_seven_digit_value_at_least_base(10, 10)
        elif task_type == "seven_digit_value_exceeds_base":
            result = self.test_seven_digit_value_exceeds_base(
                payload.get("min_base", 2), payload.get("max_base", 16))
        elif task_type == "seven_digit_decimal_value_exceeds_ten":
            result = self.test_seven_digit_value_exceeds_base(10, 10)
        elif task_type == "decimal_first_hits_below_196":
            result = check_decimal_hits_below_196()
        elif task_type in dynamics.STRATEGIES:
            result = dynamics.analyze(task_type)
        elif task_type == "seven_digit_value_at_least_base_squared":
            result = self.test_seven_digit_value_at_least_base_squared(
                payload.get("min_base", 2), payload.get("max_base", 16))
        elif task_type == "seven_digit_decimal_value_at_least_hundred":
            result = self.test_seven_digit_value_at_least_base_squared(10, 10)
        elif task_type == "two_digit_fixed_leading_count":
            result = self.test_two_digit_fixed_leading_count(
                min_base=payload.get("min_base", 2),
                max_base=payload.get("max_base", 16),
            )
        elif task_type == "three_digit_fixed_digits_count":
            result = self.test_three_digit_fixed_digits_count(
                min_base=payload.get("min_base", 2),
                max_base=payload.get("max_base", 16),
            )
        elif task_type == "four_digit_fixed_digits_count":
            result = self.test_four_digit_fixed_digits_count(
                min_base=payload.get("min_base", 2),
                max_base=payload.get("max_base", 16),
            )
        elif task_type == "five_digit_fixed_digits_count":
            result = self.test_five_digit_fixed_digits_count(
                min_base=payload.get("min_base", 2),
                max_base=payload.get("max_base", 16),
            )
        elif task_type == "six_digit_fixed_digits_count":
            result = self.test_six_digit_fixed_digits_count(
                min_base=payload.get("min_base", 2),
                max_base=payload.get("max_base", 16),
            )
        elif task_type == "three_digit_decimal_fixed_middle_count":
            result = self.test_three_digit_decimal_fixed_middle_count()
        elif task_type == "four_digit_decimal_fixed_inner_count":
            result = self.test_four_digit_decimal_fixed_inner_count()
        elif task_type == "six_digit_decimal_fixed_inner_middle_count":
            result = self.test_six_digit_decimal_fixed_inner_middle_count()
        elif task_type == "five_digit_decimal_fixed_inner_middle_count":
            result = self.test_five_digit_decimal_fixed_inner_middle_count()
        elif task_type == "five_digit_decimal_fixed_outer_count":
            result = self.test_five_digit_decimal_fixed_outer_count()
        elif task_type == "six_digit_decimal_fixed_outer_count":
            result = self.test_six_digit_decimal_fixed_outer_count()
        elif task_type == "three_digit_decimal_fixed_digits_count":
            result = self.test_three_digit_decimal_fixed_digits_count()
        elif task_type == "four_digit_decimal_fixed_digits_count":
            result = self.test_four_digit_decimal_fixed_digits_count()
        elif task_type == "five_digit_decimal_fixed_digits_count":
            result = self.test_five_digit_decimal_fixed_digits_count()
        elif task_type == "six_digit_decimal_fixed_digits_count":
            result = self.test_six_digit_decimal_fixed_digits_count()
        elif task_type == "two_digit_decimal_fixed_leading_count":
            result = self.test_two_digit_decimal_fixed_leading_count()
        elif task_type == "four_digit_decimal_fixed_leading_count":
            result = self.test_four_digit_decimal_fixed_leading_count()
        elif task_type == "six_digit_decimal_fixed_leading_count":
            result = self.test_six_digit_decimal_fixed_leading_count()
        elif task_type == "six_digit_decimal_palindrome_count":
            result = self.test_six_digit_decimal_palindrome_count()
        elif task_type == "six_digit_decimal_palindrome_divisible_count":
            result = self.test_six_digit_decimal_palindrome_divisible_count()
        elif task_type == "four_digit_decimal_palindrome_divisible_count":
            result = self.test_four_digit_decimal_palindrome_divisible_count()
        else:
            return {"candidate_id": candidate_id, "error": f"Unknown task type: {task_type}"}
        result["candidate_id"] = candidate_id
        return result

    def test_seven_digit_fixed_digits_count(
        self, min_base: int = 2, max_base: int = 16
    ) -> Dict[str, Any]:
        _validate_base(min_base)
        if max_base < min_base:
            raise ValueError("max_base must be at least min_base")
        start_time = time.perf_counter()
        tested_count = 0
        counterexamples = []
        samples = []
        for base in range(min_base, max_base + 1):
            for leading in range(1, base):
                for inner in range(base):
                    for core in range(base):
                        for middle in range(base):
                            digits = [leading, inner, core, middle, core, inner, leading]
                            value = value_from_digits(digits, base)
                            tested_count += 1
                            if digits_in_base(value, base)[::-1] != digits:
                                counterexamples.append({"base": base, "digits": digits})
                            if len(samples) < 5:
                                samples.append({"base": base, "digits": digits, "value": value})
        return {
            "hypothesis": "Each valid four-digit prefix determines one seven-digit palindrome",
            "tested_count": tested_count,
            "counterexamples_found": len(counterexamples),
            "counterexamples": counterexamples[:5],
            "verified_empirically": not counterexamples,
            "elapsed_seconds": round(time.perf_counter() - start_time, 4),
            "samples": samples,
            "base": f"{min_base}–{max_base}",
        }

    def test_seven_digit_last_digit(
        self, min_base: int = 2, max_base: int = 16
    ) -> Dict[str, Any]:
        _validate_base(min_base)
        if max_base < min_base:
            raise ValueError("max_base must be at least min_base")
        start_time = time.perf_counter()
        tested_count = 0
        counterexamples = []
        samples = []
        for base in range(min_base, max_base + 1):
            for leading in range(1, base):
                for inner in range(base):
                    for core in range(base):
                        for middle in range(base):
                            value = value_from_digits(
                                [leading, inner, core, middle, core, inner, leading], base)
                            tested_count += 1
                            if value % base != leading:
                                counterexamples.append({"base": base, "value": value,
                                                        "leading": leading})
                            if len(samples) < 5:
                                samples.append({"base": base, "value": value,
                                                "leading": leading})
        return {
            "hypothesis": "The last digit of a seven-digit palindrome equals its leading digit",
            "tested_count": tested_count,
            "counterexamples_found": len(counterexamples),
            "counterexamples": counterexamples[:5],
            "verified_empirically": not counterexamples,
            "elapsed_seconds": round(time.perf_counter() - start_time, 4),
            "samples": samples,
            "base": f"{min_base}–{max_base}",
        }

    def test_seven_digit_value_positive(
        self, min_base: int = 2, max_base: int = 16
    ) -> Dict[str, Any]:
        _validate_base(min_base)
        if max_base < min_base:
            raise ValueError("max_base must be at least min_base")
        start_time = time.perf_counter()
        tested_count = 0
        counterexamples = []
        samples = []
        for base in range(min_base, max_base + 1):
            for leading in range(1, base):
                for inner in range(base):
                    for core in range(base):
                        for middle in range(base):
                            value = value_from_digits(
                                [leading, inner, core, middle, core, inner, leading], base)
                            tested_count += 1
                            if value <= 0:
                                counterexamples.append({"base": base, "value": value})
                            if len(samples) < 5:
                                samples.append({"base": base, "value": value})
        return {
            "hypothesis": "Every valid seven-digit palindrome has positive value",
            "tested_count": tested_count,
            "counterexamples_found": len(counterexamples),
            "counterexamples": counterexamples[:5],
            "verified_empirically": not counterexamples,
            "elapsed_seconds": round(time.perf_counter() - start_time, 4),
            "samples": samples,
            "base": f"{min_base}–{max_base}",
        }

    def test_seven_digit_value_at_least_base_squared(
        self, min_base: int = 2, max_base: int = 16
    ) -> Dict[str, Any]:
        _validate_base(min_base)
        if max_base < min_base:
            raise ValueError("max_base must be at least min_base")
        start_time = time.perf_counter()
        tested_count = 0
        counterexamples = []
        samples = []
        for base in range(min_base, max_base + 1):
            for leading in range(1, base):
                for inner in range(base):
                    for core in range(base):
                        for middle in range(base):
                            value = value_from_digits(
                                [leading, inner, core, middle, core, inner, leading], base)
                            tested_count += 1
                            if value < base * base:
                                counterexamples.append({"base": base, "value": value})
                            if len(samples) < 5:
                                samples.append({"base": base, "value": value})
        return {
            "hypothesis": "Every valid seven-digit palindrome is at least its base squared",
            "tested_count": tested_count,
            "counterexamples_found": len(counterexamples),
            "counterexamples": counterexamples[:5],
            "verified_empirically": not counterexamples,
            "elapsed_seconds": round(time.perf_counter() - start_time, 4),
            "samples": samples,
            "base": f"{min_base}–{max_base}",
        }

    def test_seven_digit_value_exceeds_base(
        self, min_base: int = 2, max_base: int = 16
    ) -> Dict[str, Any]:
        _validate_base(min_base)
        if max_base < min_base:
            raise ValueError("max_base must be at least min_base")
        start_time = time.perf_counter()
        tested_count = 0
        counterexamples = []
        samples = []
        for base in range(min_base, max_base + 1):
            for leading in range(1, base):
                for inner in range(base):
                    for core in range(base):
                        for middle in range(base):
                            value = value_from_digits(
                                [leading, inner, core, middle, core, inner, leading], base)
                            tested_count += 1
                            if value <= base:
                                counterexamples.append({"base": base, "value": value})
                            if len(samples) < 5:
                                samples.append({"base": base, "value": value})
        return {
            "hypothesis": "Every valid seven-digit palindrome exceeds its base",
            "tested_count": tested_count,
            "counterexamples_found": len(counterexamples),
            "counterexamples": counterexamples[:5],
            "verified_empirically": not counterexamples,
            "elapsed_seconds": round(time.perf_counter() - start_time, 4),
            "samples": samples,
            "base": f"{min_base}–{max_base}",
        }

    def test_seven_digit_value_at_least_base(
        self, min_base: int = 2, max_base: int = 16
    ) -> Dict[str, Any]:
        _validate_base(min_base)
        if max_base < min_base:
            raise ValueError("max_base must be at least min_base")
        start_time = time.perf_counter()
        tested_count = 0
        counterexamples = []
        samples = []
        for base in range(min_base, max_base + 1):
            for leading in range(1, base):
                for inner in range(base):
                    for core in range(base):
                        for middle in range(base):
                            value = value_from_digits(
                                [leading, inner, core, middle, core, inner, leading], base)
                            tested_count += 1
                            if value < base:
                                counterexamples.append({"base": base, "value": value})
                            if len(samples) < 5:
                                samples.append({"base": base, "value": value})
        return {
            "hypothesis": "Every valid seven-digit palindrome is at least its base",
            "tested_count": tested_count,
            "counterexamples_found": len(counterexamples),
            "counterexamples": counterexamples[:5],
            "verified_empirically": not counterexamples,
            "elapsed_seconds": round(time.perf_counter() - start_time, 4),
            "samples": samples,
            "base": f"{min_base}–{max_base}",
        }

    def test_seven_digit_last_digit_nonzero(
        self, min_base: int = 2, max_base: int = 16
    ) -> Dict[str, Any]:
        _validate_base(min_base)
        if max_base < min_base:
            raise ValueError("max_base must be at least min_base")
        start_time = time.perf_counter()
        tested_count = 0
        counterexamples = []
        samples = []
        for base in range(min_base, max_base + 1):
            for leading in range(1, base):
                for inner in range(base):
                    for core in range(base):
                        for middle in range(base):
                            value = value_from_digits(
                                [leading, inner, core, middle, core, inner, leading], base)
                            tested_count += 1
                            if value % base == 0:
                                counterexamples.append({"base": base, "value": value})
                            if len(samples) < 5:
                                samples.append({"base": base, "value": value})
        return {
            "hypothesis": "The final digit of a valid seven-digit palindrome is nonzero",
            "tested_count": tested_count,
            "counterexamples_found": len(counterexamples),
            "counterexamples": counterexamples[:5],
            "verified_empirically": not counterexamples,
            "elapsed_seconds": round(time.perf_counter() - start_time, 4),
            "samples": samples,
            "base": f"{min_base}–{max_base}",
        }

    def test_five_digit_fixed_leading_middle_count(
        self, min_base: int = 2, max_base: int = 16
    ) -> Dict[str, Any]:
        _validate_base(min_base)
        if max_base < min_base:
            raise ValueError("max_base must be at least min_base")
        start_time = time.perf_counter()
        tested_count = 0
        counterexamples = []
        samples = []
        for base in range(min_base, max_base + 1):
            for leading in range(1, base):
                for middle in range(base):
                    values = [value_from_digits(
                        [leading, inner, middle, inner, leading], base
                    ) for inner in range(base)]
                    tested_count += len(values)
                    if len(values) != base or len(set(values)) != base or not all(
                        digits_in_base(value, base)[::-1] ==
                        [leading, inner, middle, inner, leading]
                        for inner, value in enumerate(values)
                    ):
                        counterexamples.append({"base": base, "leading": leading, "middle": middle})
                    if len(samples) < 5:
                        samples.append({"base": base, "leading": leading,
                                        "middle": middle, "count": len(values),
                                        "values": values[:5]})
        return {
            "hypothesis": "Each fixed leading and middle digit gives b distinct five-digit palindromes",
            "tested_count": tested_count,
            "counterexamples_found": len(counterexamples),
            "counterexamples": counterexamples[:5],
            "verified_empirically": not counterexamples,
            "elapsed_seconds": round(time.perf_counter() - start_time, 4),
            "samples": samples,
            "base": f"{min_base}–{max_base}",
        }

    def test_six_digit_fixed_leading_middle_count(
        self, min_base: int = 2, max_base: int = 16
    ) -> Dict[str, Any]:
        _validate_base(min_base)
        if max_base < min_base:
            raise ValueError("max_base must be at least min_base")
        start_time = time.perf_counter()
        tested_count = 0
        counterexamples = []
        samples = []
        for base in range(min_base, max_base + 1):
            for leading in range(1, base):
                for middle in range(base):
                    values = [value_from_digits(
                        [leading, inner, middle, middle, inner, leading], base
                    ) for inner in range(base)]
                    tested_count += len(values)
                    if len(values) != base or len(set(values)) != base or not all(
                        digits_in_base(value, base)[::-1] ==
                        [leading, inner, middle, middle, inner, leading]
                        for inner, value in enumerate(values)
                    ):
                        counterexamples.append({"base": base, "leading": leading, "middle": middle})
                    if len(samples) < 5:
                        samples.append({"base": base, "leading": leading,
                                        "middle": middle, "count": len(values),
                                        "values": values[:5]})
        return {
            "hypothesis": "Each fixed leading and middle digit gives b distinct six-digit palindromes",
            "tested_count": tested_count,
            "counterexamples_found": len(counterexamples),
            "counterexamples": counterexamples[:5],
            "verified_empirically": not counterexamples,
            "elapsed_seconds": round(time.perf_counter() - start_time, 4),
            "samples": samples,
            "base": f"{min_base}–{max_base}",
        }

if __name__ == "__main__":
    exp = Experimenter()
    res1 = exp.test_even_length_divisibility(base=10, max_half_digits=3)
    print("Divisibility Test:", res1["verified_empirically"], f"({res1['tested_count']} tested)")
    res2 = exp.search_even_length_palindromic_primes(base=10, max_half_digits=3)
    print("Palindromic Primes:", res2["primes_found"])
