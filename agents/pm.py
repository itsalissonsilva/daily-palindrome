"""
Research Manager Agent (The Research Director / PI)
Maintains the Research Curriculum DAG, prioritizes low-hanging fruit,
allocates verification tasks, and coordinates the daily research cycle.
"""

import copy
import json
import os
import tempfile
from enum import Enum
from typing import Dict, Any, List


class ItemStatus(str, Enum):
    """Persistent lifecycle states for a research candidate."""

    QUEUED = "QUEUED"
    QUEUED_DEFERRED = "QUEUED_DEFERRED"
    IN_PROGRESS = "IN_PROGRESS"
    CERTIFIED_PROVEN = "CERTIFIED_PROVEN"
    VERIFIED_IN_LEAN = "VERIFIED_IN_LEAN"  # Accepted legacy value.
    PARTIAL_SORRY = "PARTIAL_SORRY"  # Accepted legacy retryable value.
    COUNTEREXAMPLE_FOUND = "COUNTEREXAMPLE_FOUND"
    FAILED_RETRYABLE = "FAILED_RETRYABLE"
    FAILED_PERMANENT = "FAILED_PERMANENT"
    BLOCKED = "BLOCKED"


PROVEN_STATUSES = {ItemStatus.CERTIFIED_PROVEN.value, ItemStatus.VERIFIED_IN_LEAN.value}
ACTIONABLE_STATUSES = {ItemStatus.QUEUED.value}

ALLOWED_TRANSITIONS = {
    ItemStatus.QUEUED.value: {
        ItemStatus.IN_PROGRESS.value,
        ItemStatus.QUEUED_DEFERRED.value,
        ItemStatus.BLOCKED.value,
    },
    ItemStatus.QUEUED_DEFERRED.value: {ItemStatus.QUEUED.value, ItemStatus.BLOCKED.value},
    ItemStatus.IN_PROGRESS.value: {
        ItemStatus.CERTIFIED_PROVEN.value,
        ItemStatus.COUNTEREXAMPLE_FOUND.value,
        ItemStatus.FAILED_RETRYABLE.value,
        ItemStatus.FAILED_PERMANENT.value,
        ItemStatus.PARTIAL_SORRY.value,
        ItemStatus.BLOCKED.value,
    },
    ItemStatus.FAILED_RETRYABLE.value: {ItemStatus.QUEUED.value, ItemStatus.BLOCKED.value},
    ItemStatus.PARTIAL_SORRY.value: {ItemStatus.QUEUED.value, ItemStatus.BLOCKED.value},
    ItemStatus.BLOCKED.value: {ItemStatus.QUEUED.value, ItemStatus.QUEUED_DEFERRED.value},
    ItemStatus.COUNTEREXAMPLE_FOUND.value: {ItemStatus.QUEUED.value},
    ItemStatus.FAILED_PERMANENT.value: {ItemStatus.QUEUED.value},
    ItemStatus.CERTIFIED_PROVEN.value: set(),
    ItemStatus.VERIFIED_IN_LEAN.value: set(),
}


DEFAULT_CURRICULUM = {
    "schema_version": 1,
    "project_name": "Research Collective",
    "theme": "Palindromic Number Theory",
    "current_cycle": 1,
    "frontier": [
        {
            "id": "DEF-001",
            "title": "Digit and Palindrome Axiomatic Foundations",
            "tier": 0,
            "status": "QUEUED",
            "type": "definition",
            "module": "Common",
            "declaration_name": "IsPalindrome",
            "dependencies": []
        },
        {
            "id": "LEMMA-000",
            "title": "Single-digit numbers are palindromes in any valid base",
            "tier": 1,
            "status": "QUEUED",
            "type": "lemma",
            "module": "Common",
            "lemma_name": "single_digit_is_palindrome",
            "dependencies": ["DEF-001"],
            "empirical_task": {"type": "single_digit_check"}
        },
        {
            "id": "LEMMA-001",
            "title": "Two-digit palindromes in base 10 are divisible by 11",
            "tier": 1,
            "status": "QUEUED",
            "type": "lemma",
            "module": "ParityDivisibility",
            "lemma_name": "two_digit_palindrome_div_11",
            "dependencies": ["DEF-001"],
            "empirical_task": {"type": "even_length_divisibility", "base": 10, "max_half_digits": 1}
        },
        {
            "id": "LEMMA-002",
            "title": "Four-digit palindromes in base 10 are divisible by 11",
            "tier": 1,
            "status": "QUEUED",
            "type": "lemma",
            "module": "ParityDivisibility",
            "lemma_name": "four_digit_palindrome_div_11",
            "dependencies": ["DEF-001"],
            "empirical_task": {"type": "even_length_divisibility", "base": 10, "max_half_digits": 2}
        },
        {
            "id": "LEMMA-003",
            "title": "Six-digit palindromes in base 10 are divisible by 11",
            "tier": 1,
            "status": "QUEUED",
            "type": "lemma",
            "module": "ParityDivisibility",
            "lemma_name": "six_digit_palindrome_div_11",
            "dependencies": ["DEF-001"],
            "empirical_task": {"type": "even_length_divisibility", "base": 10, "max_half_digits": 3}
        },
        {
            "id": "LEMMA-004",
            "title": "General base-b two-digit palindromes are divisible by (b + 1)",
            "tier": 1,
            "status": "QUEUED",
            "type": "lemma",
            "module": "ParityDivisibility",
            "lemma_name": "base_b_two_digit_div",
            "dependencies": ["DEF-001"],
            "empirical_task": {"type": "even_length_divisibility", "base": 2, "max_half_digits": 1}
        },
        {
            "id": "THM-001",
            "title": "11 is the unique two-digit palindromic prime in base 10",
            "tier": 1,
            "status": "QUEUED",
            "type": "theorem",
            "module": "ParityDivisibility",
            "lemma_name": "two_digit_prime_is_11",
            "dependencies": ["LEMMA-001"],
            "empirical_task": {"type": "even_length_palindromic_primes", "base": 10, "max_half_digits": 1}
        },
        {
            "id": "CONJ-002",
            "title": "Carrieless square identity for (10^k + 1)^2",
            "tier": 2,
            "status": "QUEUED_DEFERRED",
            "type": "lemma",
            "module": "Powers",
            "lemma_name": "carrieless_square_identity",
            "dependencies": ["DEF-001", "LEMMA-001"],
            "empirical_task": {"type": "carrieless_square_check", "base": 10, "max_exponent": 8}
        },
        {
            "id": "CONJ-003",
            "title": "Single-digit numbers are sums of three base-b palindromes",
            "tier": 3,
            "status": "QUEUED_DEFERRED",
            "type": "lemma",
            "module": "Additive",
            "lemma_name": "single_digit_sum_three_palindromes",
            "dependencies": ["LEMMA-000"],
            "empirical_task": {"type": "single_digit_three_palindrome_sum"}
        },
        {
            "id": "ENUM-001",
            "title": "The two-digit palindrome constructor is injective in every valid base",
            "tier": 4,
            "status": "QUEUED",
            "type": "lemma",
            "module": "Enumeration",
            "lemma_name": "two_digit_palindrome_constructor_injective",
            "dependencies": ["LEMMA-004"],
            "empirical_task": {
                "type": "two_digit_constructor_injective",
                "min_base": 2,
                "max_base": 16
            }
        },
        {
            "id": "ENUM-002",
            "title": "The canonical two-digit palindrome construction yields b - 1 distinct values",
            "tier": 5,
            "status": "QUEUED",
            "type": "lemma",
            "module": "Enumeration",
            "lemma_name": "two_digit_palindrome_count",
            "dependencies": ["ENUM-001"],
            "empirical_task": {
                "type": "two_digit_palindrome_count",
                "min_base": 2,
                "max_base": 16
            }
        },
        {
            "id": "ENUM-003",
            "title": "The three-digit palindrome constructor uniquely determines both digits",
            "tier": 6,
            "status": "QUEUED",
            "type": "lemma",
            "module": "Enumeration",
            "lemma_name": "three_digit_palindrome_constructor_injective",
            "dependencies": ["ENUM-002"],
            "empirical_task": {
                "type": "three_digit_constructor_injective",
                "min_base": 2,
                "max_base": 16
            }
        },
        {
            "id": "ENUM-004",
            "title": "Fixing the leading digit makes the three-digit constructor injective in the middle digit",
            "tier": 7,
            "status": "QUEUED",
            "type": "lemma",
            "module": "Enumeration",
            "lemma_name": "three_digit_middle_constructor_injective",
            "dependencies": ["ENUM-003"],
            "empirical_task": {
                "type": "three_digit_middle_constructor_injective",
                "min_base": 2,
                "max_base": 16
            }
        },
        {
            "id": "ENUM-005",
            "title": "Fixing the middle digit makes the three-digit constructor injective in the leading digit",
            "tier": 8,
            "status": "QUEUED",
            "type": "lemma",
            "module": "Enumeration",
            "lemma_name": "three_digit_leading_constructor_injective",
            "dependencies": ["ENUM-004"],
            "empirical_task": {
                "type": "three_digit_leading_constructor_injective",
                "min_base": 2,
                "max_base": 16
            }
        },
        {
            "id": "ENUM-006",
            "title": "Each fixed valid leading digit yields b distinct three-digit palindromes",
            "tier": 9,
            "status": "QUEUED",
            "type": "lemma",
            "module": "Enumeration",
            "lemma_name": "three_digit_fixed_leading_count",
            "dependencies": ["ENUM-004", "ENUM-005"],
            "empirical_task": {
                "type": "three_digit_fixed_leading_count",
                "min_base": 2,
                "max_base": 16
            }
        },
        {
            "id": "ENUM-007",
            "title": "All three-digit palindromes have b(b - 1) distinct canonical values",
            "tier": 10,
            "status": "QUEUED",
            "type": "lemma",
            "module": "Enumeration",
            "lemma_name": "three_digit_palindrome_count",
            "dependencies": ["ENUM-006"],
            "empirical_task": {
                "type": "three_digit_palindrome_count",
                "min_base": 2,
                "max_base": 16
            }
        },
        {
            "id": "ENUM-008",
            "title": "The four-digit palindrome constructor uniquely determines both digits",
            "tier": 11,
            "status": "QUEUED",
            "type": "lemma",
            "module": "Enumeration",
            "lemma_name": "four_digit_palindrome_constructor_injective",
            "dependencies": ["ENUM-007"],
            "empirical_task": {
                "type": "four_digit_constructor_injective",
                "min_base": 2,
                "max_base": 16
            }
        },
        {
            "id": "ENUM-009",
            "title": "Each fixed valid leading digit yields b distinct four-digit palindromes",
            "tier": 12,
            "status": "QUEUED",
            "type": "lemma",
            "module": "Enumeration",
            "lemma_name": "four_digit_fixed_leading_count",
            "dependencies": ["ENUM-008"],
            "empirical_task": {
                "type": "four_digit_fixed_leading_count",
                "min_base": 2,
                "max_base": 16
            }
        },
        {
            "id": "ENUM-010",
            "title": "All four-digit palindromes have b(b - 1) distinct canonical values",
            "tier": 13,
            "status": "QUEUED",
            "type": "lemma",
            "module": "Enumeration",
            "lemma_name": "four_digit_palindrome_count",
            "dependencies": ["ENUM-009"],
            "empirical_task": {
                "type": "four_digit_palindrome_count",
                "min_base": 2,
                "max_base": 16
            }
        },
        {
            "id": "ENUM-011",
            "title": "The five-digit palindrome constructor uniquely determines its digits",
            "tier": 14,
            "status": "QUEUED",
            "type": "lemma",
            "module": "Enumeration",
            "lemma_name": "five_digit_palindrome_constructor_injective",
            "dependencies": ["ENUM-010"],
            "empirical_task": {
                "type": "five_digit_constructor_injective",
                "min_base": 2,
                "max_base": 16
            }
        },
        {
            "id": "ENUM-012",
            "title": "Each fixed valid outer digit pair yields b distinct five-digit palindromes",
            "tier": 15,
            "status": "QUEUED",
            "type": "lemma",
            "module": "Enumeration",
            "lemma_name": "five_digit_fixed_outer_count",
            "dependencies": ["ENUM-011"],
            "empirical_task": {
                "type": "five_digit_fixed_outer_count",
                "min_base": 2,
                "max_base": 16
            }
        },
        {
            "id": "ENUM-013",
            "title": "Each fixed valid leading digit yields b squared distinct five-digit palindromes",
            "tier": 16,
            "status": "QUEUED",
            "type": "lemma",
            "module": "Enumeration",
            "lemma_name": "five_digit_fixed_leading_count",
            "dependencies": ["ENUM-012"],
            "empirical_task": {
                "type": "five_digit_fixed_leading_count",
                "min_base": 2,
                "max_base": 16
            }
        },
        {
            "id": "ENUM-014",
            "title": "All five-digit palindromes have b squared times (b - 1) distinct canonical values",
            "tier": 17,
            "status": "QUEUED",
            "type": "lemma",
            "module": "Enumeration",
            "lemma_name": "five_digit_palindrome_count",
            "dependencies": ["ENUM-013"],
            "empirical_task": {
                "type": "five_digit_palindrome_count",
                "min_base": 2,
                "max_base": 16
            }
        },
        {
            "id": "ENUM-015",
            "title": "The six-digit palindrome constructor uniquely determines its three digits",
            "tier": 18,
            "status": "QUEUED",
            "type": "lemma",
            "module": "Enumeration",
            "lemma_name": "six_digit_palindrome_constructor_injective",
            "dependencies": ["ENUM-014"],
            "empirical_task": {
                "type": "six_digit_constructor_injective",
                "min_base": 2,
                "max_base": 16
            }
        },
        {
            "id": "ENUM-016",
            "title": "Each fixed valid leading and inner digit pair yields b distinct six-digit palindromes",
            "tier": 19,
            "status": "QUEUED",
            "type": "lemma",
            "module": "Enumeration",
            "lemma_name": "six_digit_fixed_outer_count",
            "dependencies": ["ENUM-015"],
            "empirical_task": {
                "type": "six_digit_fixed_outer_count",
                "min_base": 2,
                "max_base": 16
            }
        },
        {
            "id": "ENUM-017",
            "title": "Each fixed valid leading digit yields b squared distinct six-digit palindromes",
            "tier": 20,
            "status": "QUEUED",
            "type": "lemma",
            "module": "Enumeration",
            "lemma_name": "six_digit_fixed_leading_count",
            "dependencies": ["ENUM-016"],
            "empirical_task": {
                "type": "six_digit_fixed_leading_count",
                "min_base": 2,
                "max_base": 16
            }
        },
        {
            "id": "ENUM-018",
            "title": "All six-digit palindromes have b squared times (b - 1) distinct canonical values",
            "tier": 21,
            "status": "QUEUED",
            "type": "lemma",
            "module": "Enumeration",
            "lemma_name": "six_digit_palindrome_count",
            "dependencies": ["ENUM-017"],
            "empirical_task": {
                "type": "six_digit_palindrome_count",
                "min_base": 2,
                "max_base": 16
            }
        },
        {
            "id": "ENUM-019",
            "title": "There are exactly 900 distinct canonical six-digit decimal palindromes",
            "tier": 22,
            "status": "QUEUED",
            "type": "lemma",
            "module": "Enumeration",
            "lemma_name": "six_digit_decimal_palindrome_count",
            "dependencies": ["ENUM-018"],
            "empirical_task": {"type": "six_digit_decimal_palindrome_count"}
        },
        {
            "id": "ENUM-020",
            "title": "All 900 canonical six-digit decimal palindromes are divisible by 11",
            "tier": 23,
            "status": "QUEUED",
            "type": "lemma",
            "module": "Enumeration",
            "lemma_name": "six_digit_decimal_palindrome_divisible_count",
            "dependencies": ["ENUM-019", "LEMMA-003"],
            "empirical_task": {"type": "six_digit_decimal_palindrome_divisible_count"}
        },
        {
            "id": "ENUM-021",
            "title": "There are exactly 90 distinct canonical four-digit decimal palindromes",
            "tier": 24,
            "status": "QUEUED",
            "type": "lemma",
            "module": "Enumeration",
            "lemma_name": "four_digit_decimal_palindrome_count",
            "dependencies": ["ENUM-010"],
            "empirical_task": {"type": "four_digit_decimal_palindrome_count"}
        },
        {
            "id": "ENUM-022",
            "title": "All 90 canonical four-digit decimal palindromes are divisible by 11",
            "tier": 25,
            "status": "QUEUED",
            "type": "lemma",
            "module": "Enumeration",
            "lemma_name": "four_digit_decimal_palindrome_divisible_count",
            "dependencies": ["ENUM-021", "LEMMA-002"],
            "empirical_task": {"type": "four_digit_decimal_palindrome_divisible_count"}
        },
        {
            "id": "ENUM-023",
            "title": "There are exactly nine distinct canonical two-digit decimal palindromes",
            "tier": 26,
            "status": "QUEUED",
            "type": "lemma",
            "module": "Enumeration",
            "lemma_name": "two_digit_decimal_palindrome_count",
            "dependencies": ["ENUM-002"],
            "empirical_task": {"type": "two_digit_decimal_palindrome_count"}
        },
        {
            "id": "ENUM-024",
            "title": "All nine canonical two-digit decimal palindromes are divisible by 11",
            "tier": 27,
            "status": "QUEUED",
            "type": "lemma",
            "module": "Enumeration",
            "lemma_name": "two_digit_decimal_palindrome_divisible_count",
            "dependencies": ["ENUM-023", "LEMMA-001"],
            "empirical_task": {"type": "two_digit_decimal_palindrome_divisible_count"}
        },
        {
            "id": "ENUM-025",
            "title": "There are exactly 90 distinct canonical three-digit decimal palindromes",
            "tier": 28,
            "status": "QUEUED",
            "type": "lemma",
            "module": "Enumeration",
            "lemma_name": "three_digit_decimal_palindrome_count",
            "dependencies": ["ENUM-007"],
            "empirical_task": {"type": "three_digit_decimal_palindrome_count"}
        },
        {
            "id": "ENUM-026",
            "title": "There are exactly 900 distinct canonical five-digit decimal palindromes",
            "tier": 29,
            "status": "QUEUED",
            "type": "lemma",
            "module": "Enumeration",
            "lemma_name": "five_digit_decimal_palindrome_count",
            "dependencies": ["ENUM-025", "ENUM-014"],
            "empirical_task": {"type": "five_digit_decimal_palindrome_count"}
        },
        {
            "id": "ENUM-027",
            "title": "Each nonzero decimal leading digit yields exactly 100 distinct five-digit palindromes",
            "tier": 30,
            "status": "QUEUED",
            "type": "lemma",
            "module": "Enumeration",
            "lemma_name": "five_digit_decimal_fixed_leading_count",
            "dependencies": ["ENUM-013", "ENUM-026"],
            "empirical_task": {"type": "five_digit_decimal_fixed_leading_count"}
        },
        {
            "id": "ENUM-028",
            "title": "Each nonzero decimal leading digit yields exactly 100 distinct six-digit palindromes",
            "tier": 31,
            "status": "QUEUED",
            "type": "lemma",
            "module": "Enumeration",
            "lemma_name": "six_digit_decimal_fixed_leading_count",
            "dependencies": ["ENUM-027", "ENUM-017"],
            "empirical_task": {"type": "six_digit_decimal_fixed_leading_count"}
        },
        {
            "id": "ENUM-029",
            "title": "Each nonzero decimal leading digit yields exactly ten distinct three-digit palindromes",
            "tier": 32,
            "status": "QUEUED",
            "type": "lemma",
            "module": "Enumeration",
            "lemma_name": "three_digit_decimal_fixed_leading_count",
            "dependencies": ["ENUM-006", "ENUM-025"],
            "empirical_task": {"type": "three_digit_decimal_fixed_leading_count"}
        },
        {
            "id": "ENUM-030",
            "title": "Each nonzero decimal leading digit yields exactly ten distinct four-digit palindromes",
            "tier": 33,
            "status": "QUEUED",
            "type": "lemma",
            "module": "Enumeration",
            "lemma_name": "four_digit_decimal_fixed_leading_count",
            "dependencies": ["ENUM-029", "ENUM-009"],
            "empirical_task": {"type": "four_digit_decimal_fixed_leading_count"}
        },
        {
            "id": "ENUM-031",
            "title": "Each nonzero decimal leading digit yields exactly one two-digit palindrome",
            "tier": 34,
            "status": "QUEUED",
            "type": "lemma",
            "module": "Enumeration",
            "lemma_name": "two_digit_decimal_fixed_leading_count",
            "dependencies": ["ENUM-023", "ENUM-030"],
            "empirical_task": {"type": "two_digit_decimal_fixed_leading_count"}
        },
        {
            "id": "ENUM-032",
            "title": "Each decimal middle digit yields exactly nine distinct three-digit palindromes",
            "tier": 35,
            "status": "QUEUED",
            "type": "lemma",
            "module": "Enumeration",
            "lemma_name": "three_digit_decimal_fixed_middle_count",
            "dependencies": ["ENUM-031", "ENUM-005", "ENUM-025"],
            "empirical_task": {"type": "three_digit_decimal_fixed_middle_count"}
        },
        {
            "id": "ENUM-033",
            "title": "Each decimal inner digit yields exactly nine distinct four-digit palindromes",
            "tier": 36,
            "status": "QUEUED",
            "type": "lemma",
            "module": "Enumeration",
            "lemma_name": "four_digit_decimal_fixed_inner_count",
            "dependencies": ["ENUM-032", "ENUM-008", "ENUM-021"],
            "empirical_task": {"type": "four_digit_decimal_fixed_inner_count"}
        },
        {
            "id": "ENUM-034",
            "title": "Each fixed decimal inner and middle digit pair yields exactly nine distinct five-digit palindromes",
            "tier": 37,
            "status": "QUEUED",
            "type": "lemma",
            "module": "Enumeration",
            "lemma_name": "five_digit_decimal_fixed_inner_middle_count",
            "dependencies": ["ENUM-033", "ENUM-011", "ENUM-026"],
            "empirical_task": {"type": "five_digit_decimal_fixed_inner_middle_count"}
        },
        {
            "id": "ENUM-035",
            "title": "Each fixed decimal inner and middle digit pair yields exactly nine distinct six-digit palindromes",
            "tier": 38,
            "status": "QUEUED",
            "type": "lemma",
            "module": "Enumeration",
            "lemma_name": "six_digit_decimal_fixed_inner_middle_count",
            "dependencies": ["ENUM-034", "ENUM-015", "ENUM-028"],
            "empirical_task": {"type": "six_digit_decimal_fixed_inner_middle_count"}
        },
        {
            "id": "ENUM-036",
            "title": "Each fixed nonzero decimal leading and inner digit pair yields exactly ten distinct five-digit palindromes",
            "tier": 39,
            "status": "QUEUED",
            "type": "lemma",
            "module": "Enumeration",
            "lemma_name": "five_digit_decimal_fixed_outer_count",
            "dependencies": ["ENUM-012", "ENUM-027", "ENUM-035"],
            "empirical_task": {"type": "five_digit_decimal_fixed_outer_count"}
        },
        {
            "id": "ENUM-037",
            "title": "Each fixed nonzero decimal leading and inner digit pair yields exactly ten distinct six-digit palindromes",
            "tier": 40,
            "status": "QUEUED",
            "type": "lemma",
            "module": "Enumeration",
            "lemma_name": "six_digit_decimal_fixed_outer_count",
            "dependencies": ["ENUM-036", "ENUM-016", "ENUM-035"],
            "empirical_task": {"type": "six_digit_decimal_fixed_outer_count"}
        },
        {
            "id": "ENUM-038",
            "title": "Each fixed nonzero leading and middle decimal digit pair determines one three-digit palindrome",
            "tier": 41,
            "status": "QUEUED",
            "type": "lemma",
            "module": "Enumeration",
            "lemma_name": "three_digit_decimal_fixed_digits_count",
            "dependencies": ["ENUM-029", "ENUM-032"],
            "empirical_task": {"type": "three_digit_decimal_fixed_digits_count"}
        },
        {
            "id": "ENUM-039",
            "title": "Each fixed nonzero leading and inner decimal digit pair determines one four-digit palindrome",
            "tier": 42,
            "status": "QUEUED",
            "type": "lemma",
            "module": "Enumeration",
            "lemma_name": "four_digit_decimal_fixed_digits_count",
            "dependencies": ["ENUM-038", "ENUM-030", "ENUM-033"],
            "empirical_task": {"type": "four_digit_decimal_fixed_digits_count"}
        },
        {
            "id": "ENUM-040",
            "title": "Each fixed nonzero leading, inner, and middle decimal digit triple determines one five-digit palindrome",
            "tier": 43,
            "status": "QUEUED",
            "type": "lemma",
            "module": "Enumeration",
            "lemma_name": "five_digit_decimal_fixed_digits_count",
            "dependencies": ["ENUM-039", "ENUM-034", "ENUM-036"],
            "empirical_task": {"type": "five_digit_decimal_fixed_digits_count"}
        },
        {
            "id": "ENUM-041",
            "title": "Each fixed nonzero leading, inner, and middle decimal digit triple determines one six-digit palindrome",
            "tier": 44,
            "status": "QUEUED",
            "type": "lemma",
            "module": "Enumeration",
            "lemma_name": "six_digit_decimal_fixed_digits_count",
            "dependencies": ["ENUM-040", "ENUM-035", "ENUM-037"],
            "empirical_task": {"type": "six_digit_decimal_fixed_digits_count"}
        },
        {
            "id": "ENUM-042",
            "title": "Each fixed middle digit in base b yields b - 1 distinct three-digit palindromes",
            "tier": 45,
            "status": "QUEUED",
            "type": "lemma",
            "module": "Enumeration",
            "lemma_name": "three_digit_fixed_middle_count",
            "dependencies": ["ENUM-005", "ENUM-032", "ENUM-041"],
            "empirical_task": {"type": "three_digit_fixed_middle_count", "min_base": 2, "max_base": 16}
        },
        {
            "id": "ENUM-043",
            "title": "Each fixed inner digit in base b yields b - 1 distinct four-digit palindromes",
            "tier": 46,
            "status": "QUEUED",
            "type": "lemma",
            "module": "Enumeration",
            "lemma_name": "four_digit_fixed_inner_count",
            "dependencies": ["ENUM-042", "ENUM-008", "ENUM-033"],
            "empirical_task": {"type": "four_digit_fixed_inner_count", "min_base": 2, "max_base": 16}
        },
        {
            "id": "ENUM-044",
            "title": "Each fixed valid leading and middle digit pair in base b determines one three-digit palindrome",
            "tier": 47, "status": "QUEUED", "type": "lemma", "module": "Enumeration",
            "lemma_name": "three_digit_fixed_digits_count",
            "dependencies": ["ENUM-042", "ENUM-038"],
            "empirical_task": {"type": "three_digit_fixed_digits_count", "min_base": 2, "max_base": 16}
        },
        {
            "id": "ENUM-045",
            "title": "Each fixed valid leading and inner digit pair in base b determines one four-digit palindrome",
            "tier": 48, "status": "QUEUED", "type": "lemma", "module": "Enumeration",
            "lemma_name": "four_digit_fixed_digits_count",
            "dependencies": ["ENUM-044", "ENUM-043", "ENUM-039"],
            "empirical_task": {"type": "four_digit_fixed_digits_count", "min_base": 2, "max_base": 16}
        },
        {
            "id": "ENUM-046",
            "title": "Each fixed valid leading, inner, and middle digit triple in base b determines one five-digit palindrome",
            "tier": 49, "status": "QUEUED", "type": "lemma", "module": "Enumeration",
            "lemma_name": "five_digit_fixed_digits_count",
            "dependencies": ["ENUM-045", "ENUM-040", "ENUM-034"],
            "empirical_task": {"type": "five_digit_fixed_digits_count", "min_base": 2, "max_base": 16}
        },
        {
            "id": "ENUM-047",
            "title": "Each fixed valid leading, inner, and middle digit triple in base b determines one six-digit palindrome",
            "tier": 50, "status": "QUEUED", "type": "lemma", "module": "Enumeration",
            "lemma_name": "six_digit_fixed_digits_count",
            "dependencies": ["ENUM-046", "ENUM-041", "ENUM-035"],
            "empirical_task": {"type": "six_digit_fixed_digits_count", "min_base": 2, "max_base": 16}
        },
        {
            "id": "ENUM-048",
            "title": "Each valid leading digit in base b determines one two-digit palindrome",
            "tier": 51, "status": "QUEUED", "type": "lemma", "module": "Enumeration",
            "lemma_name": "two_digit_fixed_leading_count",
            "dependencies": ["ENUM-001", "ENUM-031"],
            "empirical_task": {"type": "two_digit_fixed_leading_count", "min_base": 2, "max_base": 16}
        },
        {
            "id": "ENUM-049",
            "title": "Each fixed inner and middle digit pair in base b yields b - 1 distinct five-digit palindromes",
            "tier": 52, "status": "QUEUED", "type": "lemma", "module": "Enumeration",
            "lemma_name": "five_digit_fixed_inner_middle_count",
            "dependencies": ["ENUM-048", "ENUM-034", "ENUM-011"],
            "empirical_task": {"type": "five_digit_fixed_inner_middle_count", "min_base": 2, "max_base": 16}
        },
        {
            "id": "ENUM-050", "title": "Each fixed inner and middle digit pair in base b yields b - 1 distinct six-digit palindromes",
            "tier": 53, "status": "QUEUED", "type": "lemma", "module": "Enumeration",
            "lemma_name": "six_digit_fixed_inner_middle_count",
            "dependencies": ["ENUM-049", "ENUM-047", "ENUM-015"],
            "empirical_task": {"type": "six_digit_fixed_inner_middle_count", "min_base": 2, "max_base": 16}
        },
        {
            "id": "ENUM-051", "title": "Each fixed inner digit in base b yields b(b - 1) distinct six-digit palindromes",
            "tier": 54, "status": "QUEUED", "type": "lemma", "module": "Enumeration",
            "lemma_name": "six_digit_fixed_inner_count",
            "dependencies": ["ENUM-050", "ENUM-028"],
            "empirical_task": {"type": "six_digit_fixed_inner_count", "min_base": 2, "max_base": 16}
        },
        {
            "id": "ENUM-052", "title": "Each fixed inner digit in base b yields b(b - 1) distinct five-digit palindromes",
            "tier": 55, "status": "QUEUED", "type": "lemma", "module": "Enumeration",
            "lemma_name": "five_digit_fixed_inner_count",
            "dependencies": ["ENUM-049", "ENUM-051"],
            "empirical_task": {"type": "five_digit_fixed_inner_count", "min_base": 2, "max_base": 16}
        },
        {
            "id": "ENUM-053", "title": "Each fixed middle digit in base b yields b(b - 1) distinct five-digit palindromes",
            "tier": 56, "status": "QUEUED", "type": "lemma", "module": "Enumeration",
            "lemma_name": "five_digit_fixed_middle_count",
            "dependencies": ["ENUM-052", "ENUM-046"],
            "empirical_task": {"type": "five_digit_fixed_middle_count", "min_base": 2, "max_base": 16}
        },
        {
            "id": "ENUM-054", "title": "Each fixed middle digit in base b yields b(b - 1) distinct six-digit palindromes",
            "tier": 57, "status": "QUEUED", "type": "lemma", "module": "Enumeration",
            "lemma_name": "six_digit_fixed_middle_count",
            "dependencies": ["ENUM-053", "ENUM-050"],
            "empirical_task": {"type": "six_digit_fixed_middle_count", "min_base": 2, "max_base": 16}
        },
        {
            "id": "ENUM-055", "title": "Each decimal middle digit yields exactly 90 five-digit palindromes",
            "tier": 58, "status": "QUEUED", "type": "lemma", "module": "Enumeration",
            "lemma_name": "five_digit_decimal_fixed_middle_count",
            "dependencies": ["ENUM-053", "ENUM-026"],
            "empirical_task": {"type": "five_digit_decimal_fixed_middle_count"}
        },
        {
            "id": "ENUM-056", "title": "Each decimal middle digit yields exactly 90 six-digit palindromes",
            "tier": 59, "status": "QUEUED", "type": "lemma", "module": "Enumeration",
            "lemma_name": "six_digit_decimal_fixed_middle_count",
            "dependencies": ["ENUM-055", "ENUM-054", "ENUM-019"],
            "empirical_task": {"type": "six_digit_decimal_fixed_middle_count"}
        },
        {
            "id": "ENUM-057", "title": "Each decimal inner digit yields exactly 90 five-digit palindromes",
            "tier": 60, "status": "QUEUED", "type": "lemma", "module": "Enumeration",
            "lemma_name": "five_digit_decimal_fixed_inner_count",
            "dependencies": ["ENUM-052", "ENUM-056"],
            "empirical_task": {"type": "five_digit_decimal_fixed_inner_count"}
        },
        {
            "id": "ENUM-058", "title": "Each decimal inner digit yields exactly 90 six-digit palindromes",
            "tier": 61, "status": "QUEUED", "type": "lemma", "module": "Enumeration",
            "lemma_name": "six_digit_decimal_fixed_inner_count",
            "dependencies": ["ENUM-051", "ENUM-057"],
            "empirical_task": {"type": "six_digit_decimal_fixed_inner_count"}
        },
        {
            "id": "ENUM-059", "title": "Each fixed leading and middle digit gives b distinct five-digit palindromes",
            "tier": 62, "status": "QUEUED", "type": "lemma", "module": "Enumeration",
            "lemma_name": "five_digit_fixed_leading_middle_count",
            "dependencies": ["ENUM-058", "ENUM-011"],
            "empirical_task": {"type": "five_digit_fixed_leading_middle_count", "min_base": 2, "max_base": 16}
        },
        {
            "id": "ENUM-060", "title": "Each fixed decimal leading and middle digit gives ten five-digit palindromes",
            "tier": 63, "status": "QUEUED", "type": "lemma", "module": "Enumeration",
            "lemma_name": "five_digit_decimal_fixed_leading_middle_count",
            "dependencies": ["ENUM-059"],
            "empirical_task": {"type": "five_digit_decimal_fixed_leading_middle_count"}
        },
        {
            "id": "ENUM-061", "title": "Each fixed leading and middle digit gives b distinct six-digit palindromes",
            "tier": 64, "status": "QUEUED", "type": "lemma", "module": "Enumeration",
            "lemma_name": "six_digit_fixed_leading_middle_count",
            "dependencies": ["ENUM-060", "ENUM-015"],
            "empirical_task": {"type": "six_digit_fixed_leading_middle_count", "min_base": 2, "max_base": 16}
        },
        {
            "id": "ENUM-062", "title": "Each fixed decimal leading and middle digit gives ten six-digit palindromes",
            "tier": 65, "status": "QUEUED", "type": "lemma", "module": "Enumeration",
            "lemma_name": "six_digit_decimal_fixed_leading_middle_count",
            "dependencies": ["ENUM-061"],
            "empirical_task": {"type": "six_digit_decimal_fixed_leading_middle_count"}
        },
        {
            "id": "ENUM-063", "title": "Each valid four-digit prefix determines one seven-digit palindrome in base b",
            "tier": 66, "status": "QUEUED", "type": "lemma", "module": "Enumeration",
            "lemma_name": "seven_digit_fixed_digits_count",
            "dependencies": ["ENUM-062", "ENUM-047"],
            "empirical_task": {"type": "seven_digit_fixed_digits_count", "min_base": 2, "max_base": 16}
        },
        {
            "id": "ENUM-064", "title": "Each valid four-digit decimal prefix determines one seven-digit palindrome",
            "tier": 67, "status": "QUEUED", "type": "lemma", "module": "Enumeration",
            "lemma_name": "seven_digit_decimal_fixed_digits_count",
            "dependencies": ["ENUM-063"],
            "empirical_task": {"type": "seven_digit_decimal_fixed_digits_count"}
        },
        {
            "id": "ENUM-065", "title": "The last digit of a seven-digit palindrome equals its leading digit in base b",
            "tier": 68, "status": "QUEUED", "type": "lemma", "module": "Enumeration",
            "lemma_name": "seven_digit_last_digit", "dependencies": ["ENUM-063"],
            "empirical_task": {"type": "seven_digit_last_digit", "min_base": 2, "max_base": 16}
        },
        {
            "id": "ENUM-066", "title": "The last decimal digit of a seven-digit palindrome equals its leading digit",
            "tier": 69, "status": "QUEUED", "type": "lemma", "module": "Enumeration",
            "lemma_name": "seven_digit_decimal_last_digit", "dependencies": ["ENUM-065"],
            "empirical_task": {"type": "seven_digit_decimal_last_digit"}
        },
        {
            "id": "ENUM-067", "title": "The last digit of a seven-digit palindrome is nonzero in every valid base",
            "tier": 70, "status": "QUEUED", "type": "lemma", "module": "Enumeration",
            "lemma_name": "seven_digit_last_digit_nonzero", "dependencies": ["ENUM-065"],
            "empirical_task": {"type": "seven_digit_last_digit_nonzero", "min_base": 2, "max_base": 16}
        },
        {
            "id": "ENUM-068", "title": "The last decimal digit of a seven-digit palindrome is nonzero",
            "tier": 71, "status": "QUEUED", "type": "lemma", "module": "Enumeration",
            "lemma_name": "seven_digit_decimal_last_digit_nonzero", "dependencies": ["ENUM-067"],
            "empirical_task": {"type": "seven_digit_decimal_last_digit_nonzero"}
        },
        {
            "id": "ENUM-069", "title": "Every valid seven-digit palindrome has positive value in base b",
            "tier": 72, "status": "QUEUED", "type": "lemma", "module": "Enumeration",
            "lemma_name": "seven_digit_value_positive", "dependencies": ["ENUM-067"],
            "empirical_task": {"type": "seven_digit_value_positive", "min_base": 2, "max_base": 16}
        },
        {
            "id": "ENUM-070", "title": "Every valid seven-digit decimal palindrome has positive value",
            "tier": 73, "status": "QUEUED", "type": "lemma", "module": "Enumeration",
            "lemma_name": "seven_digit_decimal_value_positive", "dependencies": ["ENUM-069"],
            "empirical_task": {"type": "seven_digit_decimal_value_positive"}
        },
        {
            "id": "ENUM-071", "title": "Every valid seven-digit palindrome is at least its base",
            "tier": 74, "status": "QUEUED", "type": "lemma", "module": "Enumeration",
            "lemma_name": "seven_digit_value_at_least_base", "dependencies": ["ENUM-069"],
            "empirical_task": {"type": "seven_digit_value_at_least_base", "min_base": 2, "max_base": 16}
        },
        {
            "id": "ENUM-072", "title": "Every valid seven-digit decimal palindrome is at least ten",
            "tier": 75, "status": "QUEUED", "type": "lemma", "module": "Enumeration",
            "lemma_name": "seven_digit_decimal_value_at_least_ten", "dependencies": ["ENUM-071"],
            "empirical_task": {"type": "seven_digit_decimal_value_at_least_ten"}
        },
        {
            "id": "ENUM-073", "title": "Every valid seven-digit palindrome exceeds its base",
            "tier": 76, "status": "QUEUED", "type": "lemma", "module": "Enumeration",
            "lemma_name": "seven_digit_value_exceeds_base", "dependencies": ["ENUM-071", "ENUM-067"],
            "empirical_task": {"type": "seven_digit_value_exceeds_base", "min_base": 2, "max_base": 16}
        },
        {
            "id": "ENUM-074", "title": "Every valid seven-digit decimal palindrome exceeds ten",
            "tier": 77, "status": "QUEUED", "type": "lemma", "module": "Enumeration",
            "lemma_name": "seven_digit_decimal_value_exceeds_ten", "dependencies": ["ENUM-073"],
            "empirical_task": {"type": "seven_digit_decimal_value_exceeds_ten"}
        },
        {
            "id": "ENUM-075", "title": "Every valid seven-digit palindrome is at least its base squared",
            "tier": 78, "status": "QUEUED", "type": "lemma", "module": "Enumeration",
            "lemma_name": "seven_digit_value_at_least_base_squared", "dependencies": ["ENUM-073"],
            "empirical_task": {"type": "seven_digit_value_at_least_base_squared", "min_base": 2, "max_base": 16}
        },
        {
            "id": "ENUM-076", "title": "Every valid seven-digit decimal palindrome is at least one hundred",
            "tier": 79, "status": "QUEUED", "type": "lemma", "module": "Enumeration",
            "lemma_name": "seven_digit_decimal_value_at_least_hundred", "dependencies": ["ENUM-075"],
            "empirical_task": {"type": "seven_digit_decimal_value_at_least_hundred"}
        },
        {
            "id": "LYC-001", "title": "All decimal seeds 1 through 195 reach a palindrome in 1 to 24 additions, with 89 first hitting at 24",
            "tier": 80, "status": "QUEUED", "type": "theorem", "module": "ReverseAdd",
            "lemma_name": "decimal_hits_below_196", "dependencies": ["DEF-001"],
            "empirical_task": {"type": "decimal_first_hits_below_196"}
        },
        {
            "id": "LYC-002", "title": "Mirrored decimal column sums with carries compute reverse-and-add, including overflow",
            "tier": 81, "status": "QUEUED", "type": "theorem", "module": "Columns",
            "lemma_name": "decimal_mirror_add_correct", "dependencies": ["LYC-001"],
            "empirical_task": {"type": "decimal_mirror_add_correct"}
        },
        {
            "id": "LYC-003", "title": "A decimal reverse-and-add hit occurs exactly when all mirror sums are below ten or all belong to {0, 11}",
            "tier": 82, "status": "QUEUED", "type": "theorem", "module": "Criterion",
            "lemma_name": "decimal_palindrome_criterion", "dependencies": ["LYC-002"],
            "empirical_task": {"type": "decimal_palindrome_criterion"}
        },
        {
            "id": "LYC-004", "title": "The 196 orbit has fixed residue constraints, but two four-digit windows with length and residue modulo 99 cannot certify avoidance",
            "tier": 83, "status": "QUEUED", "type": "theorem", "module": "Residues",
            "lemma_name": "decimal_window_limits", "dependencies": ["LYC-003"],
            "empirical_task": {"type": "decimal_window_limits"}
        },
        {
            "id": "LYC-005", "title": "Every decimal step admits a consistent hidden column and the correct output width",
            "tier": 84, "status": "QUEUED", "type": "theorem", "module": "Edges",
            "lemma_name": "decimal_backward_edge", "dependencies": ["LYC-004"],
            "empirical_task": {"type": "decimal_backward_edge"}
        },
        {
            "id": "LYC-006", "title": "One more mirrored column rules out specific entry and cycle fragments in the 112 witness",
            "tier": 85, "status": "QUEUED", "type": "theorem", "module": "Witnesses",
            "lemma_name": "decimal_112_obstruction", "dependencies": ["LYC-005"],
            "empirical_task": {"type": "decimal_112_obstruction"}
        },
        {
            "id": "LYC-007", "title": "Nine path fragments are impossible and the 196 orbit excludes 36 palindrome prefixes of the form 11de",
            "tier": 86, "status": "QUEUED", "type": "theorem", "module": "Witnesses",
            "lemma_name": "decimal_family_obstruction", "dependencies": ["LYC-006"],
            "empirical_task": {"type": "decimal_family_obstruction"}
        },
        {
            "id": "LYC-008", "title": "Bound the ancestry of palindromes beginning with 1121 and check the short 196 orbit",
            "tier": 87, "status": "QUEUED_DEFERRED", "type": "theorem", "module": "PrefixRanks",
            "lemma_name": "decimal_1121_rank", "dependencies": ["LYC-007"],
            "empirical_task": {"type": "decimal_1121_rank"}
        },
        {
            "id": "LYC-009", "title": "A conditional reduction for 196: persistent mirror energy above nine times the mass would exclude every palindrome",
            "tier": 88, "status": "QUEUED", "type": "theorem", "module": "Energy",
            "lemma_name": "decimal_energy_reduction", "dependencies": ["LYC-003"],
            "empirical_task": {"type": "decimal_energy_reduction"}
        },
        {
            "id": "LYC-010", "title": "Bound successor energy from local digit sums for both possible widths",
            "tier": 89, "status": "QUEUED_DEFERRED", "type": "theorem", "module": "EnergyTransfer",
            "lemma_name": "decimal_energy_transfer", "dependencies": ["LYC-009"],
            "empirical_task": {"type": "decimal_energy_transfer"}
        },
        {
            "id": "LYC-011", "title": "Three-column statistics cannot sustain an inductive energy proof at step 401",
            "tier": 90, "status": "QUEUED", "type": "theorem", "module": "EnergyHistory",
            "lemma_name": "decimal_energy_history_obstruction", "dependencies": ["LYC-010"],
            "empirical_task": {"type": "decimal_energy_history_obstruction"}
        },
        {
            "id": "LYC-012", "title": "Three energy comparisons have no positive reverse-and-add predecessor",
            "tier": 91, "status": "QUEUED", "type": "theorem", "module": "EnergyInverse",
            "lemma_name": "decimal_energy_inverse", "dependencies": ["LYC-011"],
            "empirical_task": {"type": "decimal_energy_inverse"}
        },
        {
            "id": "LYC-013", "title": "A linked chain with the correct residue phase loses both the local guarantee and then positive energy",
            "tier": 92, "status": "QUEUED", "type": "theorem", "module": "EnergyBarrier",
            "lemma_name": "decimal_energy_guard_loss", "dependencies": ["LYC-012"],
            "empirical_task": {"type": "decimal_energy_guard_loss"}
        },
        {
            "id": "LYC-014", "title": "A sufficient exterior condition for persistence uses both possible incoming carries",
            "tier": 93, "status": "QUEUED", "type": "theorem", "module": "EnergyBarrier",
            "lemma_name": "decimal_energy_exterior", "dependencies": ["LYC-013"],
            "empirical_task": {"type": "decimal_energy_exterior"}
        },
        {
            "id": "LYC-015", "title": "The width of a 196 tail state bounds its iteration from both sides",
            "tier": 94, "status": "QUEUED", "type": "theorem", "module": "EnergyAge",
            "lemma_name": "decimal_energy_age", "dependencies": ["LYC-014"],
            "empirical_task": {"type": "decimal_energy_age"}
        },
        {
            "id": "LYC-016", "title": "Conditional persistence from backward credit certificates covering successive time intervals",
            "tier": 95, "status": "QUEUED", "type": "theorem", "module": "CreditSearch",
            "lemma_name": "decimal_backward_blocks", "dependencies": ["LYC-015"],
            "empirical_task": {"type": "decimal_backward_blocks"}
        },
        {
            "id": "LYC-017", "title": "A first energy loss must survive every earlier exterior exclusion and obey the width and residue constraints",
            "tier": 96, "status": "QUEUED", "type": "theorem", "module": "EnergyLoss",
            "lemma_name": "decimal_first_energy_loss", "dependencies": ["LYC-016"],
            "empirical_task": {"type": "decimal_first_energy_loss"}
        },
        {
            "id": "LYC-018", "title": "Matching two anchor observations and their energies still permits a later negative gap",
            "tier": 97, "status": "QUEUED", "type": "theorem", "module": "EnergySplice",
            "lemma_name": "decimal_splice_obstruction", "dependencies": ["LYC-017"],
            "empirical_task": {"type": "decimal_splice_obstruction"}
        },
        {
            "id": "LYC-019", "title": "Two folded anchor comparisons have no ancestry of the required depths",
            "tier": 98, "status": "QUEUED", "type": "theorem", "module": "FoldExamples",
            "lemma_name": "decimal_shared_inverse", "dependencies": ["LYC-018"],
            "empirical_task": {"type": "decimal_shared_inverse"}
        },
        {
            "id": "LYC-020", "title": "Every first loss admits a linked inverse history with positive credit and admissible ages",
            "tier": 99, "status": "QUEUED", "type": "theorem", "module": "PriorCredit",
            "lemma_name": "decimal_credit_ancestry", "dependencies": ["LYC-019"],
            "empirical_task": {"type": "decimal_credit_ancestry"}
        },
        {
            "id": "LYC-021", "title": "An explicit bound on missed exterior probes implies persistence and excludes a palindrome for 196",
            "tier": 100, "status": "QUEUED", "type": "theorem", "module": "SparseRenewal",
            "lemma_name": "decimal_renewal_test", "dependencies": ["LYC-020"],
            "empirical_task": {"type": "decimal_renewal_test"}
        },
        {
            "id": "LYC-022", "title": "A later exterior inherits every remaining offset of a successful probe",
            "tier": 101, "status": "QUEUED", "type": "theorem", "module": "Inheritance",
            "lemma_name": "decimal_batch_inheritance", "dependencies": ["LYC-021"],
            "empirical_task": {"type": "decimal_batch_inheritance"}
        },
        {
            "id": "LYC-023", "title": "A first loss forces a quadratic sum of signed credit deficits",
            "tier": 102, "status": "QUEUED", "type": "theorem", "module": "Deficit",
            "lemma_name": "decimal_quadratic_deficit", "dependencies": ["LYC-022"],
            "empirical_task": {"type": "decimal_quadratic_deficit"}
        },
        {
            "id": "LYC-024", "title": "Exact inverse reachability from step 261 has a unique folded endpoint at every depth",
            "tier": 103, "status": "QUEUED", "type": "theorem", "module": "Rooted",
            "lemma_name": "decimal_anchor_exact", "dependencies": ["LYC-023"],
            "empirical_task": {"type": "decimal_anchor_exact"}
        },
        {
            "id": "LYC-025", "title": "Two uniform estimates on retained columns and credit would bound failures and exclude hits from 196",
            "tier": 104, "status": "QUEUED", "type": "theorem", "module": "SplitBound",
            "lemma_name": "decimal_failure_reduction", "dependencies": ["LYC-024"],
            "empirical_task": {"type": "decimal_failure_reduction"}
        },
        {
            "id": "LYC-026", "title": "The last non-nine sum determines the exact length of the shared projection",
            "tier": 105, "status": "QUEUED", "type": "theorem", "module": "CarryReset",
            "lemma_name": "decimal_carry_reset", "dependencies": ["LYC-025"],
            "empirical_task": {"type": "decimal_carry_reset"}
        },
        {
            "id": "LYC-027", "title": "The retention estimate is equivalent to a bound on accumulated trailing nines",
            "tier": 106, "status": "QUEUED", "type": "theorem", "module": "Trail",
            "lemma_name": "decimal_retention_iff", "dependencies": ["LYC-026"],
            "empirical_task": {"type": "decimal_retention_iff"}
        },
        {
            "id": "LYC-028", "title": "A residue and carry score suffices for the exterior credit margin",
            "tier": 107, "status": "QUEUED", "type": "theorem", "module": "Residual",
            "lemma_name": "decimal_exterior_margin", "dependencies": ["LYC-027"],
            "empirical_task": {"type": "decimal_exterior_margin"}
        },
        {
            "id": "LYC-029", "title": "A bound on the union of exceptional starting intervals would imply persistence",
            "tier": 108, "status": "QUEUED", "type": "theorem", "module": "Windows",
            "lemma_name": "decimal_exception_union", "dependencies": ["LYC-028"],
            "empirical_task": {"type": "decimal_exception_union"}
        },
        {
            "id": "LYC-030", "title": "A single exterior credit inequality from step 2000 would imply no palindrome for 196",
            "tier": 109, "status": "QUEUED", "type": "theorem", "module": "CreditTail",
            "lemma_name": "decimal_single_credit_tail", "dependencies": ["LYC-029"],
            "empirical_task": {"type": "decimal_single_credit_tail"}
        },
        {
            "id": "LYC-031", "title": "Emitted digit credit and carry switches bound every exterior",
            "tier": 110, "status": "QUEUED", "type": "theorem", "module": "SwitchCredit",
            "lemma_name": "decimal_switch_floor", "dependencies": ["LYC-030"],
            "empirical_task": {"type": "decimal_switch_floor"}
        },
        {
            "id": "LYC-032", "title": "The omitted residue classes exactly decide a shortfall of the reduced score",
            "tier": 111, "status": "QUEUED", "type": "theorem", "module": "Compensation",
            "lemma_name": "decimal_residue_rescue", "dependencies": ["LYC-031"],
            "empirical_task": {"type": "decimal_residue_rescue"}
        },
        {
            "id": "LYC-033", "title": "The two-step exterior balance includes the squared differences of paired digits",
            "tier": 112, "status": "QUEUED", "type": "theorem", "module": "Pairing",
            "lemma_name": "decimal_two_step_transfer", "dependencies": ["LYC-032"],
            "empirical_task": {"type": "decimal_two_step_transfer"}
        },
        {
            "id": "LYC-034", "title": "A funded prefix within the path budget clears every shorter delay",
            "tier": 113, "status": "QUEUED", "type": "theorem", "module": "Adaptive",
            "lemma_name": "decimal_adaptive_window", "dependencies": ["LYC-033"],
            "empirical_task": {"type": "decimal_adaptive_window"}
        },
        {
            "id": "LYC-035", "title": "A digit inequality or an adaptive window at every late endpoint would imply persistence",
            "tier": 114, "status": "QUEUED", "type": "theorem", "module": "ExteriorDecision",
            "lemma_name": "decimal_exterior_decision", "dependencies": ["LYC-034"],
            "empirical_task": {"type": "decimal_exterior_decision"}
        },
        {
            "id": "LYC-036", "title": "Three simultaneous inverse layers forbid a specific fifteen-column outer word",
            "tier": 115, "status": "QUEUED", "type": "theorem", "module": "Strip",
            "lemma_name": "decimal_three_layer_exclusion", "dependencies": ["LYC-035"],
            "empirical_task": {"type": "decimal_three_layer_exclusion"}
        },
        {
            "id": "LYC-037", "title": "The excluded outer word occurs one column inward in three growth histories",
            "tier": 116, "status": "QUEUED", "type": "theorem", "module": "Placement",
            "lemma_name": "decimal_interior_examples", "dependencies": ["LYC-036"],
            "empirical_task": {"type": "decimal_interior_examples"}
        },
        {
            "id": "LYC-038", "title": "Two carry resets per step preserve separated exterior and central columns",
            "tier": 117, "status": "QUEUED", "type": "theorem", "module": "Bands",
            "lemma_name": "decimal_shared_bands", "dependencies": ["LYC-037"],
            "empirical_task": {"type": "decimal_shared_bands"}
        },
        {
            "id": "LYC-039", "title": "Exterior and central credit suffice for every compatible completion",
            "tier": 118, "status": "QUEUED", "type": "theorem", "module": "InsideCredit",
            "lemma_name": "decimal_inner_payment", "dependencies": ["LYC-038"],
            "empirical_task": {"type": "decimal_inner_payment"}
        },
        {
            "id": "LYC-040", "title": "Covering weak exteriors by two separated parts of earlier rows would imply persistence",
            "tier": 119, "status": "QUEUED", "type": "theorem", "module": "SharedTail",
            "lemma_name": "decimal_shared_tail", "dependencies": ["LYC-039"],
            "empirical_task": {"type": "decimal_shared_tail"}
        },
        {
            "id": "LYC-041", "title": "Uniform energy through 115 additions from the masked anchor",
            "tier": 120, "status": "QUEUED", "type": "theorem", "module": "BoxWindow",
            "lemma_name": "decimal_box_window", "dependencies": ["LYC-040"],
            "empirical_task": {"type": "decimal_box_window"}
        },
        {
            "id": "LYC-042", "title": "Credit transfer for arbitrary missing columns",
            "tier": 121, "status": "QUEUED", "type": "theorem", "module": "ManyBands",
            "lemma_name": "decimal_arbitrary_mask", "dependencies": ["LYC-041"],
            "empirical_task": {"type": "decimal_arbitrary_mask"}
        },
        {
            "id": "LYC-043", "title": "Shared ancestry exclusion at arbitrary depth",
            "tier": 122, "status": "QUEUED", "type": "theorem", "module": "Layered",
            "lemma_name": "decimal_layered_exclusion", "dependencies": ["LYC-042"],
            "empirical_task": {"type": "decimal_layered_exclusion"}
        },
        {
            "id": "LYC-044", "title": "Eventual failure of independent interval propagation",
            "tier": 123, "status": "QUEUED", "type": "theorem", "module": "NoHull",
            "lemma_name": "decimal_no_hull_renewal", "dependencies": ["LYC-043"],
            "empirical_task": {"type": "decimal_no_hull_renewal"}
        },
        {
            "id": "LYC-045", "title": "Conditional renewal by replaying shared ancestry",
            "tier": 124, "status": "QUEUED", "type": "theorem", "module": "BoxRenewal",
            "lemma_name": "decimal_renewal_cover", "dependencies": ["LYC-044"],
            "empirical_task": {"type": "decimal_renewal_cover"}
        },
        {
            "id": "LYC-046", "title": "Why even the complete carry trace can hide a palindrome two steps away",
            "tier": 125, "status": "QUEUED", "type": "theorem", "module": "CarryAlias",
            "lemma_name": "decimal_carry_alias", "dependencies": ["LYC-003"],
            "empirical_task": {"type": "decimal_carry_alias"}
        },
        {
            "id": "LYC-047", "title": "One true predecessor excludes an entire family of two-step palindrome candidates",
            "tier": 126, "status": "QUEUED", "type": "theorem", "module": "CarrySeparation",
            "lemma_name": "decimal_carry_separation", "dependencies": ["LYC-046"],
            "empirical_task": {"type": "decimal_carry_separation"}
        },
        {
            "id": "LYC-048", "title": "Two substitutions defeat the complete carry signature at step 2000",
            "tier": 127, "status": "QUEUED", "type": "theorem", "module": "AliasChain",
            "lemma_name": "decimal_alias_chain", "dependencies": ["LYC-047"],
            "empirical_task": {"type": "decimal_alias_chain"}
        },
        {
            "id": "LYC-049", "title": "Even six exact pair-sum markers fail to preserve a carry",
            "tier": 128, "status": "QUEUED", "type": "theorem", "module": "AliasChain",
            "lemma_name": "decimal_marked_chain", "dependencies": ["LYC-048"],
            "empirical_task": {"type": "decimal_marked_chain"}
        },
        {
            "id": "LYC-050", "title": "No single three-state folded-word classifier can certify any positive decimal orbit",
            "tier": 129, "status": "QUEUED", "type": "theorem", "module": "AllSeedThree",
            "lemma_name": "decimal_three_state_all_seeds", "dependencies": ["LYC-049"],
            "empirical_task": {"type": "decimal_three_state_all_seeds"}
        },
        {
            "id": "LYC-051", "title": "Twelve symbols encode each new digit pair after a width increase",
            "tier": 130, "status": "QUEUED", "type": "theorem", "module": "GrowthCode",
            "lemma_name": "decimal_growth_code", "dependencies": ["LYC-050"],
            "empirical_task": {"type": "decimal_growth_code"}
        },
        {
            "id": "LYC-052", "title": "Carry-free growth forces nonnegative alternating remainders across the entire row",
            "tier": 131, "status": "QUEUED", "type": "theorem", "module": "GrowthCode",
            "lemma_name": "decimal_free_growth", "dependencies": ["LYC-051"],
            "empirical_task": {"type": "decimal_free_growth"}
        },
        {
            "id": "LYC-053", "title": "A first failure for 196 would require a history of at least twice its width plus 348 steps",
            "tier": 132, "status": "QUEUED", "type": "theorem", "module": "FirstDepth",
            "lemma_name": "decimal_depth_cut", "dependencies": ["LYC-052"],
            "empirical_task": {"type": "decimal_depth_cut"}
        },
        {
            "id": "LYC-054", "title": "A sharp depth bound for an infinite family of first-failure histories",
            "tier": 133, "status": "QUEUED", "type": "theorem", "module": "DepthFamily",
            "lemma_name": "decimal_depth_family", "dependencies": ["LYC-053"],
            "empirical_task": {"type": "decimal_depth_family"}
        },
        {
            "id": "LYC-055", "title": "Every parent of the flat carry-free row has only sums one and ten",
            "tier": 134, "status": "QUEUED", "type": "theorem", "module": "FlatParent",
            "lemma_name": "decimal_flat_parent", "dependencies": ["LYC-054"],
            "empirical_task": {"type": "decimal_flat_parent"}
        },
        {
            "id": "LYC-056", "title": "A sharp four-step depth bound for every even-width flat target",
            "tier": 135, "status": "QUEUED", "type": "theorem", "module": "EvenFlat",
            "lemma_name": "decimal_even_flat_depth", "dependencies": ["LYC-055"],
            "empirical_task": {"type": "decimal_even_flat_depth"}
        },
        {
            "id": "LYC-057", "title": "Separated blocks must agree on the time of the last width increase",
            "tier": 136, "status": "QUEUED", "type": "theorem", "module": "CommonTiming",
            "lemma_name": "decimal_common_timing", "dependencies": ["LYC-056"],
            "empirical_task": {"type": "decimal_common_timing"}
        },
        {
            "id": "LYC-058", "title": "Reading a decimal addition backward gives a cost of 99 per carry at its place value",
            "tier": 137, "status": "QUEUED", "type": "theorem", "module": "ReverseCost",
            "lemma_name": "decimal_reverse_cost", "dependencies": ["LYC-057"],
            "empirical_task": {"type": "decimal_reverse_cost"}
        },
        {
            "id": "LYC-059", "title": "Two endpoint integers detect every carry-free input in up to four unchanged-width additions",
            "tier": 138, "status": "QUEUED", "type": "theorem", "module": "EndpointTest",
            "lemma_name": "decimal_endpoint_test", "dependencies": ["LYC-058"],
            "empirical_task": {"type": "decimal_endpoint_test"}
        },
        {
            "id": "LYC-060", "title": "Every pre-growth checkpoint returns at the next width in one to five additions",
            "tier": 139, "status": "QUEUED", "type": "theorem", "module": "WidthReturn",
            "lemma_name": "decimal_width_return", "dependencies": ["LYC-059"],
            "empirical_task": {"type": "decimal_width_return"}
        },
        {
            "id": "LYC-061", "title": "Adjacent checkpoints of 196 determine the elapsed time and the exact carry test",
            "tier": 140, "status": "QUEUED", "type": "theorem", "module": "WidthClock",
            "lemma_name": "decimal_width_clock", "dependencies": ["LYC-060"],
            "empirical_task": {"type": "decimal_width_clock"}
        },
        {
            "id": "LYC-062", "title": "A conditional width-induction criterion for palindrome avoidance from 196",
            "tier": 141, "status": "QUEUED", "type": "theorem", "module": "WidthReturn",
            "lemma_name": "decimal_width_induction", "dependencies": ["LYC-061"],
            "empirical_task": {"type": "decimal_width_induction"}
        },
        {
            "id": "LYC-063", "title": "Every seven successive widths starting at seven or above include a width without a positive-time palindrome",
            "tier": 142, "status": "QUEUED", "type": "theorem", "module": "WidthGap",
            "lemma_name": "decimal_palindrome_width_gap", "dependencies": ["LYC-062"],
            "empirical_task": {"type": "decimal_palindrome_width_gap"}
        }
    ],
    "proven_knowledge_base": [],
    "daily_cycles": []
}

class ProjectManager:
    """Orchestrates research priorities, tracks the DAG, and executes research cycles."""

    def __init__(self, state_file: str):
        self.state_file = state_file
        self.state = self.load_state()

    def load_state(self) -> Dict[str, Any]:
        """Load and validate state without silently discarding corrupt data."""
        if not os.path.exists(self.state_file):
            state = copy.deepcopy(DEFAULT_CURRICULUM)
            self.validate_state(state)
            return state

        try:
            with open(self.state_file, "r", encoding="utf-8") as f:
                state = json.load(f)
        except (OSError, json.JSONDecodeError) as exc:
            raise RuntimeError(f"Unable to load research state {self.state_file}: {exc}") from exc

        self._migrate_state(state)
        self.validate_state(state)
        return state

    @staticmethod
    def _migrate_state(state: Dict[str, Any]) -> None:
        """Apply backward-compatible in-memory defaults for older state files."""
        state.setdefault("schema_version", 1)
        state.setdefault("daily_cycles", [])
        state.setdefault("proven_knowledge_base", [])
        for item in state.get("frontier", []):
            item.setdefault("retry_count", 0)
            if item.get("id") == "DEF-001":
                item.setdefault("declaration_name", "IsPalindrome")

    @staticmethod
    def validate_state(state: Dict[str, Any]) -> None:
        """Validate the state schema and prove that the dependency graph is a DAG."""
        if not isinstance(state, dict) or not isinstance(state.get("frontier"), list):
            raise ValueError("Research state must contain a frontier list")

        frontier = state["frontier"]
        ids = [item.get("id") for item in frontier]
        if any(not isinstance(item_id, str) or not item_id for item_id in ids):
            raise ValueError("Every frontier item must have a non-empty string id")
        if len(ids) != len(set(ids)):
            raise ValueError("Frontier item ids must be unique")

        known_ids = set(ids)
        valid_statuses = {status.value for status in ItemStatus}
        proven_ids = state.get("proven_knowledge_base", [])
        if not isinstance(proven_ids, list) or len(proven_ids) != len(set(proven_ids)):
            raise ValueError("proven_knowledge_base must be a list of unique ids")
        if set(proven_ids) - known_ids:
            raise ValueError("proven_knowledge_base contains unknown frontier ids")
        graph: Dict[str, List[str]] = {}
        for item in frontier:
            status = item.get("status")
            if status not in valid_statuses:
                raise ValueError(f"Unknown status {status!r} for {item['id']}")
            dependencies = item.get("dependencies", [])
            if not isinstance(dependencies, list):
                raise ValueError(f"Dependencies for {item['id']} must be a list")
            missing = set(dependencies) - known_ids
            if missing:
                raise ValueError(f"Unknown dependencies for {item['id']}: {sorted(missing)}")
            if item["id"] in proven_ids and status not in PROVEN_STATUSES:
                raise ValueError(f"Proven item {item['id']} has non-proven status {status}")
            graph[item["id"]] = dependencies

        visiting = set()
        visited = set()

        def visit(item_id: str) -> None:
            if item_id in visiting:
                raise ValueError(f"Dependency cycle detected at {item_id}")
            if item_id in visited:
                return
            visiting.add(item_id)
            for dependency in graph[item_id]:
                visit(dependency)
            visiting.remove(item_id)
            visited.add(item_id)

        for item_id in ids:
            visit(item_id)

    def save_state(self):
        """Persist validated state atomically so interruption cannot truncate it."""
        self.validate_state(self.state)
        state_dir = os.path.dirname(os.path.abspath(self.state_file))
        os.makedirs(state_dir, exist_ok=True)
        temp_path = None
        try:
            with tempfile.NamedTemporaryFile(
                "w", encoding="utf-8", dir=state_dir, delete=False, suffix=".tmp"
            ) as temp_file:
                temp_path = temp_file.name
                json.dump(self.state, temp_file, indent=2)
                temp_file.write("\n")
                temp_file.flush()
                os.fsync(temp_file.fileno())
            os.replace(temp_path, self.state_file)
        finally:
            if temp_path and os.path.exists(temp_path):
                os.unlink(temp_path)

    def get_low_hanging_fruit(self) -> List[Dict[str, Any]]:
        """
        Returns active items ready for testing:
        Prerequisites satisfied and sorted by lowest tier first.
        """
        proven_ids = set(self.state.get("proven_knowledge_base", []))
        ready_items = []

        for item in self.state["frontier"]:
            # Deferred, failed, and blocked work must be activated explicitly.
            if item["status"] not in ACTIONABLE_STATUSES:
                continue
            
            # Check dependencies
            deps = item.get("dependencies", [])
            deps_met = all(dep in proven_ids for dep in deps)
            
            if deps_met:
                ready_items.append(item)

        # Sort by tier (ascending)
        ready_items.sort(key=lambda x: x.get("tier", 99))
        return ready_items

    def mark_item(self, item_id: str, new_status: str, telemetry: Dict[str, Any] = None):
        """Apply a validated lifecycle transition and persist its telemetry."""
        if new_status not in {status.value for status in ItemStatus}:
            raise ValueError(f"Unknown item status: {new_status}")

        item = self.get_item(item_id)
        old_status = item["status"]
        if new_status != old_status and new_status not in ALLOWED_TRANSITIONS.get(old_status, set()):
            raise ValueError(f"Invalid status transition for {item_id}: {old_status} -> {new_status}")

        item["status"] = new_status
        if telemetry is not None:
            item["last_telemetry"] = telemetry
        if new_status == ItemStatus.FAILED_RETRYABLE.value:
            item["retry_count"] = item.get("retry_count", 0) + 1
        if new_status in PROVEN_STATUSES and item_id not in self.state["proven_knowledge_base"]:
            self.state["proven_knowledge_base"].append(item_id)
        self.save_state()

    def get_item(self, item_id: str) -> Dict[str, Any]:
        for item in self.state["frontier"]:
            if item["id"] == item_id:
                return item
        raise KeyError(f"Unknown frontier item: {item_id}")

    def activate_item(self, item_id: str) -> None:
        """Move deferred or blocked work into the actionable queue."""
        self.mark_item(item_id, ItemStatus.QUEUED.value)

    def retry_item(self, item_id: str) -> None:
        """Explicitly requeue a failed item."""
        self.mark_item(item_id, ItemStatus.QUEUED.value)

    def record_cycle(self, record: Dict[str, Any]) -> None:
        self.state.setdefault("daily_cycles", []).append(record)
        self.save_state()

    def build_weekly_outlook(self) -> Dict[str, Any]:
        """Summarize the frontier for the Research Manager's Sunday review."""
        status_counts: Dict[str, int] = {}
        for item in self.state["frontier"]:
            status = item["status"]
            status_counts[status] = status_counts.get(status, 0) + 1

        proven_ids = set(self.state.get("proven_knowledge_base", []))
        advancements = [
            {"id": item["id"], "title": item["title"]}
            for item in self.state["frontier"]
            if item["id"] in proven_ids
        ]

        priorities = []
        action_by_status = {
            ItemStatus.QUEUED.value: "Advance through the empirical gate",
            ItemStatus.IN_PROGRESS.value: "Complete the active proof path",
            ItemStatus.FAILED_RETRYABLE.value: "Review evidence before an explicit retry",
            ItemStatus.PARTIAL_SORRY.value: "Replace the incomplete formal path",
            ItemStatus.FAILED_PERMANENT.value: "Reassess the conjecture and proof target",
            ItemStatus.COUNTEREXAMPLE_FOUND.value: "Study the counterexample and revise scope",
            ItemStatus.BLOCKED.value: "Resolve dependencies before activation",
            ItemStatus.QUEUED_DEFERRED.value: "Evaluate deliberate activation",
        }
        status_order = {
            ItemStatus.QUEUED.value: 0,
            ItemStatus.IN_PROGRESS.value: 1,
            ItemStatus.FAILED_RETRYABLE.value: 2,
            ItemStatus.PARTIAL_SORRY.value: 3,
            ItemStatus.BLOCKED.value: 4,
            ItemStatus.QUEUED_DEFERRED.value: 5,
            ItemStatus.COUNTEREXAMPLE_FOUND.value: 6,
            ItemStatus.FAILED_PERMANENT.value: 7,
        }
        candidates = [
            item for item in self.state["frontier"]
            if item["status"] not in PROVEN_STATUSES
        ]
        candidates.sort(key=lambda item: (
            status_order.get(item["status"], 99),
            item.get("tier", 99),
            item["id"],
        ))
        for item in candidates[:5]:
            unmet_dependencies = [
                dependency
                for dependency in item.get("dependencies", [])
                if dependency not in proven_ids
            ]
            action = action_by_status.get(item["status"], "Review next action")
            if item["status"] == ItemStatus.QUEUED.value and unmet_dependencies:
                action = f"Hold until {', '.join(unmet_dependencies)} is certified"
            priorities.append({
                "id": item["id"],
                "title": item["title"],
                "action": action,
            })

        return {
            "current_cycle": self.state.get("current_cycle", 1),
            "frontier_count": len(self.state["frontier"]),
            "proven_count": len(proven_ids),
            "status_counts": status_counts,
            "advancements": advancements,
            "priorities": priorities,
        }

    def increment_cycle(self):
        """Advances to next daily cycle."""
        self.state["current_cycle"] = self.state.get("current_cycle", 1) + 1
        self.save_state()
