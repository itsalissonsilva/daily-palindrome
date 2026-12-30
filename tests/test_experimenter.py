import unittest

from agents.experimenter import (
    Experimenter,
    decimal_first_hit,
    digits_in_base,
    is_palindrome,
    value_from_digits,
)


class ExperimenterTests(unittest.TestCase):
    def test_positive_time_and_decimal_reversal(self):
        self.assertEqual(decimal_first_hit(11, 1), (1, 22))
        self.assertEqual(decimal_first_hit(120, 1), (1, 141))
        self.assertIsNone(decimal_first_hit(89, 23))
        self.assertEqual(decimal_first_hit(89, 24), (24, 8813200023188))
        self.assertIsNone(decimal_first_hit(196, 24))

    def test_first_hits_cover_exactly_the_seeds_below_196(self):
        result = Experimenter().analyze_candidate(
            "LYC-001", {"type": "decimal_first_hits_below_196"})
        self.assertTrue(result["verified_empirically"], result["counterexamples"])
        hits = result["first_hits"]
        self.assertEqual([h["seed"] for h in hits], list(range(1, 196)))
        self.assertEqual([h["seed"] for h in hits if h["step"] == 24], [89, 98])

    def test_seven_digit_value_at_least_base_squared(self):
        result = Experimenter().analyze_candidate(
            "ENUM-075", {"type": "seven_digit_value_at_least_base_squared",
                         "min_base": 2, "max_base": 3})
        self.assertTrue(result["verified_empirically"], result)
        self.assertEqual(result["tested_count"], 2**3 + 2 * 3**3)
        self.assertEqual(result["counterexamples_found"], 0)
        self.assertEqual(result["samples"][0]["value"], 65)

    def test_seven_digit_value_exceeds_base(self):
        result = Experimenter().analyze_candidate(
            "ENUM-073", {"type": "seven_digit_value_exceeds_base",
                         "min_base": 2, "max_base": 3})
        self.assertTrue(result["verified_empirically"], result)
        self.assertEqual(result["tested_count"], 2**3 + 2 * 3**3)
        self.assertEqual(result["counterexamples_found"], 0)
        self.assertEqual(result["samples"][0]["value"], 65)

    def test_seven_digit_value_at_least_base(self):
        result = Experimenter().analyze_candidate(
            "ENUM-071", {"type": "seven_digit_value_at_least_base",
                         "min_base": 2, "max_base": 3})
        self.assertTrue(result["verified_empirically"], result)
        self.assertEqual(result["tested_count"], 2**3 + 2 * 3**3)
        self.assertEqual(result["counterexamples_found"], 0)

    def test_seven_digit_value_positive(self):
        result = Experimenter().analyze_candidate(
            "ENUM-069", {"type": "seven_digit_value_positive", "min_base": 2, "max_base": 3})
        self.assertTrue(result["verified_empirically"], result)
        self.assertEqual(result["tested_count"], 2**3 + 2 * 3**3)
        self.assertEqual(result["counterexamples_found"], 0)

    def test_seven_digit_last_digit_nonzero(self):
        result = Experimenter().analyze_candidate(
            "ENUM-067", {"type": "seven_digit_last_digit_nonzero", "min_base": 2, "max_base": 3})
        self.assertTrue(result["verified_empirically"], result)
        self.assertEqual(result["tested_count"], 2**3 + 2 * 3**3)
        self.assertEqual(result["counterexamples_found"], 0)

    def test_seven_digit_last_digit(self):
        result = Experimenter().analyze_candidate(
            "ENUM-065", {"type": "seven_digit_last_digit", "min_base": 2, "max_base": 3})
        self.assertTrue(result["verified_empirically"], result)
        self.assertEqual(result["tested_count"], 2**3 + 2 * 3**3)
        self.assertEqual(result["counterexamples_found"], 0)

    def test_seven_digit_fixed_digits_count(self):
        result = Experimenter().analyze_candidate(
            "ENUM-063", {"type": "seven_digit_fixed_digits_count",
                         "min_base": 2, "max_base": 3})
        self.assertTrue(result["verified_empirically"], result)
        self.assertEqual(result["tested_count"], 2**3 + 2 * 3**3)
        self.assertEqual(result["counterexamples_found"], 0)
        self.assertEqual(result["samples"][0]["digits"], [1, 0, 0, 0, 0, 0, 1])

    def test_digit_round_trip_across_supported_bases(self):
        for base in range(2, 17):
            for value in range(0, 250):
                digits_msd_first = digits_in_base(value, base)[::-1]
                self.assertEqual(value_from_digits(digits_msd_first, base), value)

    def test_generated_values_are_palindromes_in_every_supported_base(self):
        experimenter = Experimenter()
        for base in range(2, 17):
            values = experimenter.generate_palindromes(max_digits=4, base=base)
            self.assertTrue(values)
            self.assertTrue(all(is_palindrome(value, base) for value in values))

    def test_even_length_divisibility_does_not_depend_on_decimal_strings(self):
        experimenter = Experimenter()
        for base in range(2, 17):
            result = experimenter.test_even_length_divisibility(base, max_half_digits=3)
            self.assertTrue(result["verified_empirically"], result)
            self.assertEqual(result["counterexamples_found"], 0)

    def test_base_ten_even_length_prime_search(self):
        result = Experimenter().search_even_length_palindromic_primes(10, 3)
        self.assertTrue(result["verified_empirically"])
        self.assertEqual(result["primes_found"], [11])

    def test_carrieless_square_family_in_base_ten(self):
        result = Experimenter().test_carrieless_square_identity(10, 8)
        self.assertTrue(result["verified_empirically"], result)
        self.assertEqual(result["tested_count"], 8)
        self.assertEqual(result["counterexamples_found"], 0)

    def test_single_digits_have_constructive_three_palindrome_decompositions(self):
        result = Experimenter().test_single_digit_three_palindrome_sum()
        self.assertTrue(result["verified_empirically"], result)
        self.assertEqual(result["tested_count"], 120)
        self.assertEqual(result["counterexamples_found"], 0)

    def test_two_digit_constructor_is_injective_across_supported_bases(self):
        result = Experimenter().test_two_digit_constructor_injective(2, 16)
        self.assertTrue(result["verified_empirically"], result)
        self.assertEqual(result["tested_count"], 120)
        self.assertEqual(result["counterexamples_found"], 0)

    def test_two_digit_palindrome_count_across_supported_bases(self):
        result = Experimenter().test_two_digit_palindrome_count(2, 16)
        self.assertTrue(result["verified_empirically"], result)
        self.assertEqual(result["tested_count"], 120)
        self.assertEqual(result["counterexamples_found"], 0)

    def test_three_digit_constructor_is_injective_across_supported_bases(self):
        result = Experimenter().test_three_digit_constructor_injective(2, 16)
        self.assertTrue(result["verified_empirically"], result)
        self.assertEqual(result["tested_count"], 1360)
        self.assertEqual(result["counterexamples_found"], 0)

    def test_fixed_leading_three_digit_count_across_supported_bases(self):
        result = Experimenter().test_three_digit_fixed_leading_count(2, 16)
        self.assertTrue(result["verified_empirically"], result)
        self.assertEqual(result["tested_count"], 1360)
        self.assertEqual(result["counterexamples_found"], 0)

    def test_complete_three_digit_count_across_supported_bases(self):
        result = Experimenter().analyze_candidate(
            "ENUM-007", {"type": "three_digit_palindrome_count", "min_base": 2, "max_base": 16}
        )
        self.assertTrue(result["verified_empirically"], result)
        self.assertEqual(result["tested_count"], 1360)
        self.assertEqual(result["counterexamples_found"], 0)
        self.assertEqual(result["samples"][0]["values"], [5, 7])

    def test_four_digit_constructor_is_injective_across_supported_bases(self):
        result = Experimenter().analyze_candidate(
            "ENUM-008", {"type": "four_digit_constructor_injective", "min_base": 2, "max_base": 16}
        )
        self.assertTrue(result["verified_empirically"], result)
        self.assertEqual(result["tested_count"], 1360)
        self.assertEqual(result["counterexamples_found"], 0)
        self.assertEqual(result["samples"][0]["values"], [9, 15])

    def test_fixed_leading_four_digit_count_across_supported_bases(self):
        result = Experimenter().analyze_candidate(
            "ENUM-009", {"type": "four_digit_fixed_leading_count", "min_base": 2, "max_base": 16}
        )
        self.assertTrue(result["verified_empirically"], result)
        self.assertEqual(result["tested_count"], 1360)
        self.assertEqual(result["counterexamples_found"], 0)
        self.assertEqual(result["samples"][0]["values"], [9, 15])

    def test_complete_four_digit_count_across_supported_bases(self):
        result = Experimenter().analyze_candidate(
            "ENUM-010", {"type": "four_digit_palindrome_count", "min_base": 2, "max_base": 16}
        )
        self.assertTrue(result["verified_empirically"], result)
        self.assertEqual(result["tested_count"], 1360)
        self.assertEqual(result["counterexamples_found"], 0)
        self.assertEqual(result["samples"][0]["values"], [9, 15])

    def test_five_digit_constructor_is_injective_across_supported_bases(self):
        result = Experimenter().analyze_candidate(
            "ENUM-011", {"type": "five_digit_constructor_injective", "min_base": 2, "max_base": 16}
        )
        self.assertTrue(result["verified_empirically"], result)
        self.assertEqual(result["tested_count"], sum(base * base * (base - 1) for base in range(2, 17)))
        self.assertEqual(result["counterexamples_found"], 0)
        self.assertEqual(result["samples"][0]["values"], [17, 21, 27, 31])

    def test_fixed_outer_five_digit_count_across_supported_bases(self):
        result = Experimenter().analyze_candidate(
            "ENUM-012", {"type": "five_digit_fixed_outer_count", "min_base": 2, "max_base": 16}
        )
        self.assertTrue(result["verified_empirically"], result)
        self.assertEqual(result["tested_count"], sum(base * base * (base - 1) for base in range(2, 17)))
        self.assertEqual(result["counterexamples_found"], 0)
        self.assertEqual(result["samples"][0]["values"], [17, 21])

    def test_fixed_leading_five_digit_count_across_supported_bases(self):
        result = Experimenter().analyze_candidate(
            "ENUM-013", {"type": "five_digit_fixed_leading_count", "min_base": 2, "max_base": 16}
        )
        self.assertTrue(result["verified_empirically"], result)
        self.assertEqual(result["tested_count"], sum(base * base * (base - 1) for base in range(2, 17)))
        self.assertEqual(result["counterexamples_found"], 0)
        self.assertEqual(result["samples"][0]["values"], [17, 21, 27, 31])

    def test_complete_five_digit_count_across_supported_bases(self):
        result = Experimenter().analyze_candidate(
            "ENUM-014", {"type": "five_digit_palindrome_count", "min_base": 2, "max_base": 16}
        )
        self.assertTrue(result["verified_empirically"], result)
        self.assertEqual(result["tested_count"], sum(base * base * (base - 1) for base in range(2, 17)))
        self.assertEqual(result["counterexamples_found"], 0)
        self.assertEqual(result["samples"][0]["values"], [17, 21, 27, 31])

    def test_six_digit_constructor_is_injective_across_supported_bases(self):
        result = Experimenter().analyze_candidate(
            "ENUM-015", {"type": "six_digit_constructor_injective", "min_base": 2, "max_base": 16}
        )
        self.assertTrue(result["verified_empirically"], result)
        self.assertEqual(result["tested_count"], sum(base * base * (base - 1) for base in range(2, 17)))
        self.assertEqual(result["counterexamples_found"], 0)
        self.assertEqual(result["samples"][0]["values"], [33, 45, 51, 63])

    def test_fixed_outer_six_digit_count_across_supported_bases(self):
        result = Experimenter().analyze_candidate(
            "ENUM-016", {"type": "six_digit_fixed_outer_count", "min_base": 2, "max_base": 16}
        )
        self.assertTrue(result["verified_empirically"], result)
        self.assertEqual(result["tested_count"], sum(base * base * (base - 1) for base in range(2, 17)))
        self.assertEqual(result["counterexamples_found"], 0)
        self.assertEqual(result["samples"][0]["values"], [33, 45])

    def test_fixed_leading_six_digit_count_across_supported_bases(self):
        result = Experimenter().analyze_candidate(
            "ENUM-017", {"type": "six_digit_fixed_leading_count", "min_base": 2, "max_base": 16}
        )
        self.assertTrue(result["verified_empirically"], result)
        self.assertEqual(result["tested_count"], sum(base * base * (base - 1) for base in range(2, 17)))
        self.assertEqual(result["counterexamples_found"], 0)
        self.assertEqual(result["samples"][0]["values"], [33, 45, 51, 63])

    def test_complete_six_digit_count_across_supported_bases(self):
        result = Experimenter().analyze_candidate(
            "ENUM-018", {"type": "six_digit_palindrome_count", "min_base": 2, "max_base": 16}
        )
        self.assertTrue(result["verified_empirically"], result)
        self.assertEqual(result["tested_count"], sum(base * base * (base - 1) for base in range(2, 17)))
        self.assertEqual(result["counterexamples_found"], 0)
        self.assertEqual(result["samples"][0]["values"], [33, 45, 51, 63])

    def test_decimal_two_digit_count(self):
        result = Experimenter().analyze_candidate(
            "ENUM-023", {"type": "two_digit_decimal_palindrome_count"}
        )
        self.assertTrue(result["verified_empirically"], result)
        self.assertEqual(result["tested_count"], 9)
        self.assertEqual(result["counterexamples_found"], 0)
        self.assertEqual(result["samples"][0]["values"], [11, 22, 33, 44, 55])

    def test_decimal_two_digit_divisible_count(self):
        result = Experimenter().analyze_candidate(
            "ENUM-024", {"type": "two_digit_decimal_palindrome_divisible_count"}
        )
        self.assertTrue(result["verified_empirically"], result)
        self.assertEqual(result["tested_count"], 9)
        self.assertEqual(result["counterexamples_found"], 0)
        self.assertTrue(all(value % 11 == 0 for value in result["samples"][0]["values"]))

    def test_decimal_three_digit_count(self):
        result = Experimenter().analyze_candidate(
            "ENUM-025", {"type": "three_digit_decimal_palindrome_count"}
        )
        self.assertTrue(result["verified_empirically"], result)
        self.assertEqual(result["tested_count"], 90)
        self.assertEqual(result["counterexamples_found"], 0)
        self.assertEqual(result["samples"][0]["values"], [101, 111, 121, 131, 141])

    def test_decimal_five_digit_count(self):
        result = Experimenter().analyze_candidate(
            "ENUM-026", {"type": "five_digit_decimal_palindrome_count"}
        )
        self.assertTrue(result["verified_empirically"], result)
        self.assertEqual(result["tested_count"], 900)
        self.assertEqual(result["counterexamples_found"], 0)
        self.assertEqual(result["samples"][0]["values"],
                         [10001, 10101, 10201, 10301, 10401])

    def test_decimal_three_digit_fixed_leading_count(self):
        result = Experimenter().analyze_candidate(
            "ENUM-029", {"type": "three_digit_decimal_fixed_leading_count"}
        )
        self.assertTrue(result["verified_empirically"], result)
        self.assertEqual(result["tested_count"], 90)
        self.assertEqual(result["counterexamples_found"], 0)
        self.assertEqual(result["samples"][0]["count"], 10)
        self.assertEqual(result["samples"][0]["values"],
                         [101, 111, 121, 131, 141])

    def test_decimal_three_digit_fixed_middle_count(self):
        result = Experimenter().analyze_candidate(
            "ENUM-032", {"type": "three_digit_decimal_fixed_middle_count"}
        )
        self.assertTrue(result["verified_empirically"], result)
        self.assertEqual(result["tested_count"], 90)
        self.assertEqual(result["counterexamples_found"], 0)
        self.assertEqual(result["samples"][0]["count"], 9)
        self.assertEqual(result["samples"][0]["values"],
                         [101, 202, 303, 404, 505])

    def test_decimal_four_digit_fixed_inner_count(self):
        result = Experimenter().analyze_candidate(
            "ENUM-033", {"type": "four_digit_decimal_fixed_inner_count"}
        )
        self.assertTrue(result["verified_empirically"], result)
        self.assertEqual(result["tested_count"], 90)
        self.assertEqual(result["counterexamples_found"], 0)
        self.assertEqual(result["samples"][0]["count"], 9)
        self.assertEqual(result["samples"][0]["values"],
                         [1001, 2002, 3003, 4004, 5005])

    def test_decimal_five_digit_fixed_inner_middle_count(self):
        result = Experimenter().analyze_candidate(
            "ENUM-034", {"type": "five_digit_decimal_fixed_inner_middle_count"}
        )
        self.assertTrue(result["verified_empirically"], result)
        self.assertEqual(result["tested_count"], 900)
        self.assertEqual(result["counterexamples_found"], 0)
        self.assertEqual(result["samples"][0]["count"], 9)
        self.assertEqual(result["samples"][0]["values"],
                         [10001, 20002, 30003, 40004, 50005])

    def test_decimal_six_digit_fixed_inner_middle_count(self):
        result = Experimenter().analyze_candidate(
            "ENUM-035", {"type": "six_digit_decimal_fixed_inner_middle_count"}
        )
        self.assertTrue(result["verified_empirically"], result)
        self.assertEqual(result["tested_count"], 900)
        self.assertEqual(result["counterexamples_found"], 0)
        self.assertEqual(result["samples"][0]["values"],
                         [100001, 200002, 300003, 400004, 500005])

    def test_decimal_five_digit_fixed_outer_count(self):
        result = Experimenter().analyze_candidate(
            "ENUM-036", {"type": "five_digit_decimal_fixed_outer_count"}
        )
        self.assertTrue(result["verified_empirically"], result)
        self.assertEqual(result["tested_count"], 900)
        self.assertEqual(result["counterexamples_found"], 0)
        self.assertEqual(result["samples"][0]["values"],
                         [10001, 10101, 10201, 10301, 10401])

    def test_decimal_six_digit_fixed_outer_count(self):
        result = Experimenter().analyze_candidate(
            "ENUM-037", {"type": "six_digit_decimal_fixed_outer_count"}
        )
        self.assertTrue(result["verified_empirically"], result)
        self.assertEqual(result["tested_count"], 900)
        self.assertEqual(result["counterexamples_found"], 0)
        self.assertEqual(result["samples"][0]["values"],
                         [100001, 101101, 102201, 103301, 104401][:5])

    def test_general_three_digit_fixed_middle_count(self):
        result = Experimenter().analyze_candidate(
            "ENUM-042", {"type": "three_digit_fixed_middle_count",
                         "min_base": 2, "max_base": 16}
        )
        self.assertTrue(result["verified_empirically"], result)
        self.assertEqual(result["tested_count"], sum(b * (b - 1) for b in range(2, 17)))
        self.assertEqual(result["counterexamples_found"], 0)
        self.assertEqual(result["samples"][0]["values"], [5])

    def test_general_four_digit_fixed_inner_count(self):
        result = Experimenter().analyze_candidate(
            "ENUM-043", {"type": "four_digit_fixed_inner_count",
                         "min_base": 2, "max_base": 16}
        )
        self.assertTrue(result["verified_empirically"], result)
        self.assertEqual(result["tested_count"], sum(b * (b - 1) for b in range(2, 17)))
        self.assertEqual(result["counterexamples_found"], 0)
        self.assertEqual(result["samples"][0]["values"], [9])

    def test_general_five_digit_fixed_inner_middle_count(self):
        result = Experimenter().analyze_candidate(
            "ENUM-049", {"type": "five_digit_fixed_inner_middle_count",
                         "min_base": 2, "max_base": 16}
        )
        self.assertTrue(result["verified_empirically"], result)
        self.assertEqual(result["tested_count"], sum(b * b * (b - 1) for b in range(2, 17)))
        self.assertEqual(result["counterexamples_found"], 0)
        self.assertEqual(result["samples"][0]["values"], [17])

    def test_general_six_digit_fixed_inner_middle_count(self):
        result = Experimenter().analyze_candidate(
            "ENUM-050", {"type": "six_digit_fixed_inner_middle_count",
                         "min_base": 2, "max_base": 16}
        )
        self.assertTrue(result["verified_empirically"], result)
        self.assertEqual(result["tested_count"], sum(b * b * (b - 1) for b in range(2, 17)))
        self.assertEqual(result["counterexamples_found"], 0)
        self.assertEqual(result["samples"][0]["values"], [33])

    def test_general_six_digit_fixed_inner_count(self):
        result = Experimenter().analyze_candidate(
            "ENUM-051", {"type": "six_digit_fixed_inner_count",
                         "min_base": 2, "max_base": 16}
        )
        self.assertTrue(result["verified_empirically"], result)
        self.assertEqual(result["tested_count"], sum(b * b * (b - 1) for b in range(2, 17)))
        self.assertEqual(result["counterexamples_found"], 0)
        self.assertEqual(result["samples"][0]["values"], [33, 45])

    def test_general_five_digit_fixed_inner_count(self):
        result = Experimenter().analyze_candidate(
            "ENUM-052", {"type": "five_digit_fixed_inner_count",
                         "min_base": 2, "max_base": 16}
        )
        self.assertTrue(result["verified_empirically"], result)
        self.assertEqual(result["tested_count"], sum(b * b * (b - 1) for b in range(2, 17)))
        self.assertEqual(result["counterexamples_found"], 0)
        self.assertEqual(result["samples"][0]["values"], [17, 21])

    def test_general_five_digit_fixed_middle_count(self):
        result = Experimenter().analyze_candidate(
            "ENUM-053", {"type": "five_digit_fixed_middle_count",
                         "min_base": 2, "max_base": 16}
        )
        self.assertTrue(result["verified_empirically"], result)
        self.assertEqual(result["tested_count"], sum(b * b * (b - 1) for b in range(2, 17)))
        self.assertEqual(result["counterexamples_found"], 0)
        self.assertEqual(result["samples"][0]["values"], [17, 27])

    def test_general_six_digit_fixed_middle_count(self):
        result = Experimenter().analyze_candidate(
            "ENUM-054", {"type": "six_digit_fixed_middle_count",
                         "min_base": 2, "max_base": 16}
        )
        self.assertTrue(result["verified_empirically"], result)
        self.assertEqual(result["tested_count"], sum(b * b * (b - 1) for b in range(2, 17)))
        self.assertEqual(result["counterexamples_found"], 0)
        self.assertEqual(result["samples"][0]["values"], [33, 51])

    def test_decimal_five_digit_fixed_middle_count(self):
        result = Experimenter().analyze_candidate(
            "ENUM-055", {"type": "five_digit_decimal_fixed_middle_count"}
        )
        self.assertTrue(result["verified_empirically"], result)
        self.assertEqual(result["tested_count"], 900)
        self.assertEqual(result["counterexamples_found"], 0)
        self.assertEqual(result["samples"][0]["count"], 90)
        self.assertEqual(result["samples"][0]["values"],
                         [10001, 11011, 12021, 13031, 14041])

    def test_decimal_six_digit_fixed_middle_count(self):
        result = Experimenter().analyze_candidate(
            "ENUM-056", {"type": "six_digit_decimal_fixed_middle_count"}
        )
        self.assertTrue(result["verified_empirically"], result)
        self.assertEqual(result["tested_count"], 900)
        self.assertEqual(result["counterexamples_found"], 0)
        self.assertEqual(result["samples"][0]["count"], 90)
        self.assertEqual(result["samples"][0]["values"],
                         [100001, 110011, 120021, 130031, 140041])

    def test_decimal_five_digit_fixed_inner_count(self):
        result = Experimenter().analyze_candidate(
            "ENUM-057", {"type": "five_digit_decimal_fixed_inner_count"}
        )
        self.assertTrue(result["verified_empirically"], result)
        self.assertEqual(result["tested_count"], 900)
        self.assertEqual(result["counterexamples_found"], 0)
        self.assertEqual(result["samples"][0]["count"], 90)

    def test_decimal_six_digit_fixed_inner_count(self):
        result = Experimenter().analyze_candidate(
            "ENUM-058", {"type": "six_digit_decimal_fixed_inner_count"}
        )
        self.assertTrue(result["verified_empirically"], result)
        self.assertEqual(result["tested_count"], 900)
        self.assertEqual(result["counterexamples_found"], 0)
        self.assertEqual(result["samples"][0]["count"], 90)

    def test_five_digit_fixed_leading_middle_count(self):
        result = Experimenter().analyze_candidate(
            "ENUM-059", {"type": "five_digit_fixed_leading_middle_count",
                         "min_base": 2, "max_base": 16})
        self.assertTrue(result["verified_empirically"], result)
        self.assertEqual(result["counterexamples_found"], 0)
        self.assertEqual(result["tested_count"],
                         sum(b * b * (b - 1) for b in range(2, 17)))

    def test_six_digit_fixed_leading_middle_count(self):
        result = Experimenter().analyze_candidate(
            "ENUM-061", {"type": "six_digit_fixed_leading_middle_count",
                         "min_base": 2, "max_base": 16})
        self.assertTrue(result["verified_empirically"], result)
        self.assertEqual(result["counterexamples_found"], 0)
        self.assertEqual(result["tested_count"],
                         sum(b * b * (b - 1) for b in range(2, 17)))
        self.assertEqual(result["samples"][0]["values"], [33, 51])

    def test_general_two_digit_fixed_leading_count(self):
        result = Experimenter().analyze_candidate(
            "ENUM-048", {"type": "two_digit_fixed_leading_count",
                         "min_base": 2, "max_base": 16}
        )
        self.assertTrue(result["verified_empirically"], result)
        self.assertEqual(result["tested_count"], sum(b - 1 for b in range(2, 17)))
        self.assertEqual(result["counterexamples_found"], 0)
        self.assertEqual(result["samples"][0]["value"], 3)

    def test_general_three_digit_fixed_digits_count(self):
        result = Experimenter().analyze_candidate(
            "ENUM-044", {"type": "three_digit_fixed_digits_count",
                         "min_base": 2, "max_base": 16}
        )
        self.assertTrue(result["verified_empirically"], result)
        self.assertEqual(result["tested_count"], sum(b * (b - 1) for b in range(2, 17)))
        self.assertEqual(result["counterexamples_found"], 0)
        self.assertEqual(result["samples"][0]["value"], 5)

    def test_general_four_digit_fixed_digits_count(self):
        result = Experimenter().analyze_candidate(
            "ENUM-045", {"type": "four_digit_fixed_digits_count",
                         "min_base": 2, "max_base": 16}
        )
        self.assertTrue(result["verified_empirically"], result)
        self.assertEqual(result["tested_count"], sum(b * (b - 1) for b in range(2, 17)))
        self.assertEqual(result["counterexamples_found"], 0)
        self.assertEqual(result["samples"][0]["value"], 9)

    def test_general_five_digit_fixed_digits_count(self):
        result = Experimenter().analyze_candidate(
            "ENUM-046", {"type": "five_digit_fixed_digits_count",
                         "min_base": 2, "max_base": 16}
        )
        self.assertTrue(result["verified_empirically"], result)
        self.assertEqual(result["tested_count"],
                         sum(b * b * (b - 1) for b in range(2, 17)))
        self.assertEqual(result["counterexamples_found"], 0)
        self.assertEqual(result["samples"][0]["value"], 17)

    def test_general_six_digit_fixed_digits_count(self):
        result = Experimenter().analyze_candidate(
            "ENUM-047", {"type": "six_digit_fixed_digits_count",
                         "min_base": 2, "max_base": 16}
        )
        self.assertTrue(result["verified_empirically"], result)
        self.assertEqual(result["tested_count"],
                         sum(b * b * (b - 1) for b in range(2, 17)))
        self.assertEqual(result["counterexamples_found"], 0)
        self.assertEqual(result["samples"][0]["value"], 33)

    def test_decimal_three_digit_fixed_digits_count(self):
        result = Experimenter().analyze_candidate(
            "ENUM-038", {"type": "three_digit_decimal_fixed_digits_count"}
        )
        self.assertTrue(result["verified_empirically"], result)
        self.assertEqual(result["tested_count"], 90)
        self.assertEqual(result["counterexamples_found"], 0)
        self.assertEqual(result["samples"][0]["value"], 101)

    def test_decimal_four_digit_fixed_digits_count(self):
        result = Experimenter().analyze_candidate(
            "ENUM-039", {"type": "four_digit_decimal_fixed_digits_count"}
        )
        self.assertTrue(result["verified_empirically"], result)
        self.assertEqual(result["tested_count"], 90)
        self.assertEqual(result["counterexamples_found"], 0)
        self.assertEqual(result["samples"][0]["value"], 1001)

    def test_decimal_five_digit_fixed_digits_count(self):
        result = Experimenter().analyze_candidate(
            "ENUM-040", {"type": "five_digit_decimal_fixed_digits_count"}
        )
        self.assertTrue(result["verified_empirically"], result)
        self.assertEqual(result["tested_count"], 900)
        self.assertEqual(result["counterexamples_found"], 0)
        self.assertEqual(result["samples"][0]["value"], 10001)

    def test_decimal_six_digit_fixed_digits_count(self):
        result = Experimenter().analyze_candidate(
            "ENUM-041", {"type": "six_digit_decimal_fixed_digits_count"}
        )
        self.assertTrue(result["verified_empirically"], result)
        self.assertEqual(result["tested_count"], 900)
        self.assertEqual(result["counterexamples_found"], 0)
        self.assertEqual(result["samples"][0]["value"], 100001)

    def test_decimal_four_digit_fixed_leading_count(self):
        result = Experimenter().analyze_candidate(
            "ENUM-030", {"type": "four_digit_decimal_fixed_leading_count"}
        )
        self.assertTrue(result["verified_empirically"], result)
        self.assertEqual(result["tested_count"], 90)
        self.assertEqual(result["counterexamples_found"], 0)
        self.assertEqual(result["samples"][0]["count"], 10)
        self.assertEqual(result["samples"][0]["values"],
                         [1001, 1111, 1221, 1331, 1441])

    def test_decimal_two_digit_fixed_leading_count(self):
        result = Experimenter().analyze_candidate(
            "ENUM-031", {"type": "two_digit_decimal_fixed_leading_count"}
        )
        self.assertTrue(result["verified_empirically"], result)
        self.assertEqual(result["tested_count"], 9)
        self.assertEqual(result["counterexamples_found"], 0)
        self.assertEqual([sample["values"][0] for sample in result["samples"]],
                         [11, 22, 33, 44, 55, 66, 77, 88, 99])

    def test_decimal_five_digit_fixed_leading_count(self):
        result = Experimenter().analyze_candidate(
            "ENUM-027", {"type": "five_digit_decimal_fixed_leading_count"}
        )
        self.assertTrue(result["verified_empirically"], result)
        self.assertEqual(result["tested_count"], 900)
        self.assertEqual(result["counterexamples_found"], 0)
        self.assertEqual(result["samples"][0]["count"], 100)
        self.assertEqual(result["samples"][0]["values"],
                         [10001, 10101, 10201, 10301, 10401])

    def test_decimal_six_digit_fixed_leading_count(self):
        result = Experimenter().analyze_candidate(
            "ENUM-028", {"type": "six_digit_decimal_fixed_leading_count"}
        )
        self.assertTrue(result["verified_empirically"], result)
        self.assertEqual(result["tested_count"], 900)
        self.assertEqual(result["counterexamples_found"], 0)
        self.assertEqual(result["samples"][0]["count"], 100)
        self.assertEqual(result["samples"][0]["values"],
                         [100001, 101101, 102201, 103301, 104401])

    def test_decimal_four_digit_count(self):
        result = Experimenter().analyze_candidate(
            "ENUM-021", {"type": "four_digit_decimal_palindrome_count"}
        )
        self.assertTrue(result["verified_empirically"], result)
        self.assertEqual(result["tested_count"], 90)
        self.assertEqual(result["counterexamples_found"], 0)
        self.assertEqual(result["samples"][0]["values"],
                         [1001, 1111, 1221, 1331, 1441])

    def test_decimal_four_digit_divisible_count(self):
        result = Experimenter().analyze_candidate(
            "ENUM-022", {"type": "four_digit_decimal_palindrome_divisible_count"}
        )
        self.assertTrue(result["verified_empirically"], result)
        self.assertEqual(result["tested_count"], 90)
        self.assertEqual(result["counterexamples_found"], 0)
        self.assertTrue(all(value % 11 == 0 for value in result["samples"][0]["values"]))

    def test_decimal_six_digit_count(self):
        result = Experimenter().analyze_candidate(
            "ENUM-019", {"type": "six_digit_decimal_palindrome_count"}
        )
        self.assertTrue(result["verified_empirically"], result)
        self.assertEqual(result["tested_count"], 900)
        self.assertEqual(result["counterexamples_found"], 0)
        self.assertEqual(result["samples"][0]["values"],
                         [100001, 101101, 102201, 103301, 104401])

    def test_decimal_six_digit_divisible_count(self):
        result = Experimenter().analyze_candidate(
            "ENUM-020", {"type": "six_digit_decimal_palindrome_divisible_count"}
        )
        self.assertTrue(result["verified_empirically"], result)
        self.assertEqual(result["tested_count"], 900)
        self.assertEqual(result["counterexamples_found"], 0)
        self.assertTrue(all(value % 11 == 0 for value in result["samples"][0]["values"]))

    def test_invalid_base_is_rejected(self):
        with self.assertRaises(ValueError):
            digits_in_base(12, 1)


if __name__ == "__main__":
    unittest.main()
