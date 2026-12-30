"""
Proof Strategist Agent (The Architect)
Decomposes mathematical conjectures into modular lemmas,
identifies inductive or algebraic proof patterns,
and maps out proof strategies for the formalization agent.
"""

from typing import Dict, Any
from agents.dynamics import STRATEGIES

class ProofStrategist:
    """Decomposes conjectures into structured lemmas and proof plans."""

    def __init__(self, name: str = "ProofStrategist"):
        self.name = name

    def decompose(self, hypothesis_id: str, hypothesis_data: Dict[str, Any]) -> Dict[str, Any]:
        """
        Takes a verified empirical hypothesis and constructs a modular proof strategy.
        """
        title = hypothesis_data.get("title", "")
        empirical_type = hypothesis_data.get("empirical_task", {}).get("type")
        target_declaration = hypothesis_data.get("lemma_name") or hypothesis_data.get("declaration_name")
        target_module = hypothesis_data.get("module")

        common = {
            "hypothesis_id": hypothesis_id,
            "target_module": target_module,
            "target_declaration": target_declaration,
        }
        
        if empirical_type in STRATEGIES:
            module, hint = STRATEGIES[empirical_type]
            return common | {
                "target_module": module, "target_declaration": empirical_type,
                "strategy_type": "Decimal reverse-and-add",
                "core_insight": hint, "recommended_module": "Continuum." + module,
                "modular_lemmas": [{"id": hypothesis_id, "name": empirical_type,
                                    "statement": title, "tactic_hint": hint}],
            }

        if empirical_type == "decimal_first_hits_below_196":
            return common | {
                "strategy_type": "Bounded first positive hit",
                "core_insight": "Prove the Boolean search equivalent to a positive-time hit, then check all seeds in the Lean kernel.",
                "modular_lemmas": [{"id": hypothesis_id, "name": target_declaration,
                                    "statement": title,
                                    "tactic_hint": "Check steps 1 through 24 and exclude earlier hits for 89."}],
                "recommended_module": "Continuum.ReverseAdd",
            }

        if empirical_type in {
            "three_digit_constructor_injective",
            "three_digit_middle_constructor_injective",
            "three_digit_leading_constructor_injective",
        }:
            strategy_details = {
                "three_digit_constructor_injective": (
                    "Modular Digit Recovery",
                    "Recover both digits from equality of the complete constructor.",
                ),
                "three_digit_middle_constructor_injective": (
                    "Fixed-Leading Corollary",
                    "Apply the certified two-coordinate injectivity theorem with the same leading digit on both sides.",
                ),
                "three_digit_leading_constructor_injective": (
                    "Fixed-Middle Corollary",
                    "Apply the certified two-coordinate injectivity theorem with the same middle digit on both sides.",
                ),
            }
            strategy_type, core_insight = strategy_details[empirical_type]
            return common | {
                "strategy_type": strategy_type,
                "core_insight": core_insight,
                "modular_lemmas": [
                    {
                        "id": hypothesis_id,
                        "name": target_declaration,
                        "statement": title,
                        "tactic_hint": "specialize the certified two-coordinate constructor injectivity theorem",
                    }
                ],
                "recommended_module": "Continuum.Enumeration",
            }

        elif empirical_type == "three_digit_fixed_leading_count":
            return common | {
                "strategy_type": "Fixed-Leading Finite Enumeration",
                "core_insight": (
                    "Map the three-digit constructor over the middle digits in List.range b. "
                    "List length is b, and fixed-leading injectivity preserves Nodup."
                ),
                "modular_lemmas": [{
                    "id": hypothesis_id,
                    "name": target_declaration,
                    "statement": title,
                    "tactic_hint": "simp for length; pairwise_map and fixed-leading injectivity for Nodup",
                }],
                "recommended_module": "Continuum.Enumeration",
            }

        elif empirical_type == "three_digit_palindrome_count":
            return common | {
                "strategy_type": "Complete Three-Digit Enumeration",
                "core_insight": (
                    "Encode each valid leading and middle digit pair as one offset in "
                    "List.range (b * (b - 1)). The list has the claimed length. "
                    "Recover the digits from the certified constructor injectivity theorem, "
                    "then use quotient and remainder reconstruction to prove no two offsets collide."
                ),
                "modular_lemmas": [{
                    "id": hypothesis_id,
                    "name": target_declaration,
                    "statement": title,
                    "tactic_hint": "length by simp; pairwise_map and quotient/remainder recovery for Nodup",
                }],
                "recommended_module": "Continuum.Enumeration",
            }

        elif empirical_type == "four_digit_constructor_injective":
            return common | {
                "strategy_type": "Four-Digit Modular Recovery",
                "core_insight": (
                    "Reduce equal constructor values modulo b to recover the leading digit. "
                    "Cancel that digit and the outer base factor, then factor b + 1 "
                    "to recover the inner digit."
                ),
                "modular_lemmas": [{
                    "id": hypothesis_id,
                    "name": target_declaration,
                    "statement": title,
                    "tactic_hint": "modular recovery, cancellation, and factorization",
                }],
                "recommended_module": "Continuum.Enumeration",
            }

        elif empirical_type == "five_digit_constructor_injective":
            return common | {
                "strategy_type": "Five-Digit Modular Recovery",
                "core_insight": (
                    "Reduce the value modulo b to recover the leading digit. Cancel the "
                    "outer factor, reduce modulo b again to recover the inner digit, "
                    "then cancel to recover the middle digit."
                ),
                "modular_lemmas": [{
                    "id": hypothesis_id,
                    "name": target_declaration,
                    "statement": title,
                    "tactic_hint": "modular recovery and successive cancellation",
                }],
                "recommended_module": "Continuum.Enumeration",
            }

        elif empirical_type == "six_digit_constructor_injective":
            return common | {
                "strategy_type": "Six-Digit Modular Recovery",
                "core_insight": (
                    "Reduce equal constructor values modulo b to recover the leading "
                    "digit. Cancel the outer factor and repeat for the inner and core "
                    "digits, using canonical digit bounds at each step."
                ),
                "modular_lemmas": [{
                    "id": hypothesis_id,
                    "name": target_declaration,
                    "statement": title,
                    "tactic_hint": "successive modular recovery and cancellation",
                }],
                "recommended_module": "Continuum.Enumeration",
            }

        elif empirical_type == "six_digit_fixed_outer_count":
            return common | {
                "strategy_type": "Fixed-Outer Six-Digit Enumeration",
                "core_insight": (
                    "Map the six-digit constructor over List.range b with fixed valid "
                    "leading and inner digits. Its length is b; bounded constructor "
                    "injectivity proves the values are distinct."
                ),
                "modular_lemmas": [{
                    "id": hypothesis_id,
                    "name": target_declaration,
                    "statement": title,
                    "tactic_hint": "length by simp; pairwise_map and bounded constructor injectivity for Nodup",
                }],
                "recommended_module": "Continuum.Enumeration",
            }

        elif empirical_type == "six_digit_fixed_leading_count":
            return common | {
                "strategy_type": "Fixed-Leading Six-Digit Enumeration",
                "core_insight": (
                    "Encode the inner and core digits as quotient and remainder of an "
                    "offset in List.range (b * b). The list has length b squared. "
                    "Constructor injectivity recovers both digits, and quotient/remainder "
                    "reconstruction rules out collisions."
                ),
                "modular_lemmas": [{
                    "id": hypothesis_id,
                    "name": target_declaration,
                    "statement": title,
                    "tactic_hint": "length by simp; pairwise_map and quotient/remainder recovery for Nodup",
                }],
                "recommended_module": "Continuum.Enumeration",
            }

        elif empirical_type == "two_digit_decimal_palindrome_count":
            return common | {
                "strategy_type": "Decimal Two-Digit Count Specialization",
                "core_insight": (
                    "Specialize the certified two-digit count at base 10. "
                    "Simplify 10 minus 1 to 9 and inherit no-duplicates."
                ),
                "modular_lemmas": [{
                    "id": hypothesis_id,
                    "name": target_declaration,
                    "statement": title,
                    "tactic_hint": "simpa using two_digit_palindrome_count 10 (by omega)",
                }],
                "recommended_module": "Continuum.Enumeration",
            }

        elif empirical_type == "three_digit_decimal_palindrome_count":
            return common | {
                "strategy_type": "Decimal Three-Digit Count Specialization",
                "core_insight": (
                    "Specialize the certified three-digit count at base 10. "
                    "Simplify 10 times 9 to 90 and inherit no-duplicates."
                ),
                "modular_lemmas": [{
                    "id": hypothesis_id,
                    "name": target_declaration,
                    "statement": title,
                    "tactic_hint": "simpa using three_digit_palindrome_count 10 (by omega)",
                }],
                "recommended_module": "Continuum.Enumeration",
            }

        elif empirical_type == "five_digit_decimal_palindrome_count":
            return common | {
                "strategy_type": "Decimal Five-Digit Count Specialization",
                "core_insight": (
                    "Specialize the certified five-digit count at base 10. "
                    "Simplify 10 squared times 9 to 900 and inherit no-duplicates."
                ),
                "modular_lemmas": [{
                    "id": hypothesis_id,
                    "name": target_declaration,
                    "statement": title,
                    "tactic_hint": "simpa using five_digit_palindrome_count 10 (by omega)",
                }],
                "recommended_module": "Continuum.Enumeration",
            }

        elif empirical_type == "two_digit_decimal_fixed_leading_count":
            return common | {
                "strategy_type": "Decimal Two-Digit Fixed-Leading Singleton",
                "core_insight": (
                    "A fixed nonzero leading digit determines its repeated-digit value. "
                    "The singleton list has length one and no duplicates."
                ),
                "modular_lemmas": [{
                    "id": hypothesis_id,
                    "name": target_declaration,
                    "statement": title,
                    "tactic_hint": "simp [twoDigitFixedLeadingValues]",
                }],
                "recommended_module": "Continuum.Enumeration",
            }

        elif empirical_type == "three_digit_decimal_fixed_leading_count":
            return common | {
                "strategy_type": "Decimal Three-Digit Fixed-Leading Count Specialization",
                "core_insight": (
                    "Specialize the certified fixed-leading three-digit count at base 10. "
                    "Each nonzero leading digit has ten distinct values."
                ),
                "modular_lemmas": [{
                    "id": hypothesis_id,
                    "name": target_declaration,
                    "statement": title,
                    "tactic_hint": "simpa using three_digit_fixed_leading_count 10 leading (by omega) hleading",
                }],
                "recommended_module": "Continuum.Enumeration",
            }

        elif empirical_type == "three_digit_fixed_middle_count":
            return common | {
                "strategy_type": "Fixed-Middle Base Enumeration",
                "core_insight": (
                    "Enumerate the nonzero leading digits in base b with the middle "
                    "digit fixed. Certified constructor injectivity makes b - 1 values distinct."
                ),
                "modular_lemmas": [{
                    "id": hypothesis_id,
                    "name": target_declaration,
                    "statement": title,
                    "tactic_hint": "map List.range (b - 1) and use three_digit_leading_constructor_injective",
                }],
                "recommended_module": "Continuum.Enumeration",
            }

        elif empirical_type == "four_digit_fixed_inner_count":
            return common | {
                "strategy_type": "Fixed-Inner Base Enumeration",
                "core_insight": (
                    "Enumerate nonzero leading digits in base b with the inner digit fixed. "
                    "Four-digit constructor injectivity makes b - 1 values distinct."
                ),
                "modular_lemmas": [{
                    "id": hypothesis_id,
                    "name": target_declaration,
                    "statement": title,
                    "tactic_hint": "map List.range (b - 1) and use four_digit_palindrome_constructor_injective",
                }],
                "recommended_module": "Continuum.Enumeration",
            }

        elif empirical_type == "five_digit_fixed_inner_middle_count":
            return common | {
                "strategy_type": "Base-Wide Five-Digit Fixed-Inner-Middle Count",
                "core_insight": (
                    "Enumerate nonzero leading digits while fixing inner and middle digits. "
                    "Five-digit constructor injectivity gives b - 1 distinct values."
                ),
                "modular_lemmas": [{
                    "id": hypothesis_id,
                    "name": target_declaration,
                    "statement": title,
                    "tactic_hint": "map List.range (b - 1) and use five_digit_palindrome_constructor_injective",
                }],
                "recommended_module": "Continuum.Enumeration",
            }

        elif empirical_type == "six_digit_fixed_inner_middle_count":
            return common | {
                "strategy_type": "Base-Wide Six-Digit Fixed-Inner-Middle Count",
                "core_insight": (
                    "Enumerate nonzero leading digits with fixed inner and middle digits. "
                    "Six-digit constructor injectivity gives b - 1 distinct values."
                ),
                "modular_lemmas": [{
                    "id": hypothesis_id,
                    "name": target_declaration,
                    "statement": title,
                    "tactic_hint": "map List.range (b - 1) and use six_digit_palindrome_constructor_injective",
                }],
                "recommended_module": "Continuum.Enumeration",
            }

        elif empirical_type == "six_digit_fixed_inner_count":
            return common | {
                "strategy_type": "Base-Wide Six-Digit Fixed-Inner Count",
                "core_insight": (
                    "Encode the nonzero leading and arbitrary middle digits in a single offset. "
                    "Constructor injectivity proves b(b - 1) distinct values."
                ),
                "modular_lemmas": [{
                    "id": hypothesis_id,
                    "name": target_declaration,
                    "statement": title,
                    "tactic_hint": "recover quotient and remainder using six_digit_palindrome_constructor_injective",
                }],
                "recommended_module": "Continuum.Enumeration",
            }

        elif empirical_type == "five_digit_fixed_inner_count":
            return common | {
                "strategy_type": "Base-Wide Five-Digit Fixed-Inner Count",
                "core_insight": (
                    "Encode the nonzero leading and arbitrary middle digits in one offset. "
                    "Constructor injectivity proves b(b - 1) distinct values."
                ),
                "modular_lemmas": [{
                    "id": hypothesis_id,
                    "name": target_declaration,
                    "statement": title,
                    "tactic_hint": "recover quotient and remainder using five_digit_palindrome_constructor_injective",
                }],
                "recommended_module": "Continuum.Enumeration",
            }

        elif empirical_type == "five_digit_fixed_middle_count":
            return common | {
                "strategy_type": "Base-Wide Five-Digit Fixed-Middle Count",
                "core_insight": (
                    "Encode the nonzero leading and arbitrary inner digits in one offset. "
                    "Constructor injectivity proves b(b - 1) distinct values."
                ),
                "modular_lemmas": [{
                    "id": hypothesis_id,
                    "name": target_declaration,
                    "statement": title,
                    "tactic_hint": "recover quotient and remainder using five_digit_palindrome_constructor_injective",
                }],
                "recommended_module": "Continuum.Enumeration",
            }

        elif empirical_type == "six_digit_fixed_middle_count":
            return common | {
                "strategy_type": "Base-Wide Six-Digit Fixed-Middle Count",
                "core_insight": (
                    "Encode the nonzero leading and arbitrary inner digits in one offset. "
                    "Constructor injectivity proves b(b - 1) distinct values."
                ),
                "modular_lemmas": [{
                    "id": hypothesis_id,
                    "name": target_declaration,
                    "statement": title,
                    "tactic_hint": "recover quotient and remainder using six_digit_palindrome_constructor_injective",
                }],
                "recommended_module": "Continuum.Enumeration",
            }

        elif empirical_type in {"five_digit_decimal_fixed_middle_count",
                                "six_digit_decimal_fixed_middle_count"}:
            return common | {
                "strategy_type": "Decimal Fixed-Middle Specialization",
                "core_insight": (
                    "Specialize the certified base-wide fixed-middle enumeration to base 10. "
                    "Its length is 10 * (10 - 1) = 90 and its values are distinct."
                ),
                "modular_lemmas": [{
                    "id": hypothesis_id,
                    "name": target_declaration,
                    "statement": title,
                    "tactic_hint": "specialize the base-wide fixed-middle theorem at 10; norm_num",
                }],
                "recommended_module": "Continuum.Enumeration",
            }

        elif empirical_type in {"five_digit_decimal_fixed_inner_count",
                                "six_digit_decimal_fixed_inner_count"}:
            return common | {
                "strategy_type": "Decimal Fixed-Inner Specialization",
                "core_insight": (
                    "Specialize the certified base-wide fixed-inner enumeration to base 10. "
                    "Its length is 10 * (10 - 1) = 90 and its values are distinct."
                ),
                "modular_lemmas": [{
                    "id": hypothesis_id,
                    "name": target_declaration,
                    "statement": title,
                    "tactic_hint": "specialize the base-wide fixed-inner theorem at 10; norm_num",
                }],
                "recommended_module": "Continuum.Enumeration",
            }

        elif empirical_type in {"five_digit_fixed_leading_middle_count",
                                "five_digit_decimal_fixed_leading_middle_count"}:
            return common | {
                "strategy_type": "Five-Digit Fixed-Leading-Middle Count",
                "core_insight": (
                    "The inner digit ranges over the base; constructor injectivity "
                    "gives distinct values. Specialize to base ten for the successor."
                ),
                "modular_lemmas": [{
                    "id": hypothesis_id,
                    "name": target_declaration,
                    "statement": title,
                    "tactic_hint": "map a range through the injective five-digit constructor",
                }],
                "recommended_module": "Continuum.Enumeration",
            }

        elif empirical_type in {"seven_digit_last_digit",
                                "seven_digit_decimal_last_digit",
                                "seven_digit_last_digit_nonzero",
                                "seven_digit_decimal_last_digit_nonzero",
                                "seven_digit_value_positive",
                                "seven_digit_decimal_value_positive"}:
            return common | {
                "strategy_type": "Seven-Digit Last Digit",
                "core_insight": "The final constructor step adds the leading digit after multiplication by the base.",
                "modular_lemmas": [{"id": hypothesis_id, "name": target_declaration,
                                    "statement": title,
                                    "tactic_hint": "reduce modulo the base and simplify the bounded leading digit"}],
                "recommended_module": "Continuum.Enumeration",
            }

        elif empirical_type in {"seven_digit_value_at_least_base",
                                "seven_digit_decimal_value_at_least_ten"}:
            return common | {
                "strategy_type": "Seven-Digit Value Lower Bound",
                "core_insight": (
                    "The nonzero leading digit makes the constructor prefix positive. "
                    "The final multiplication contributes at least one whole base."
                ),
                "modular_lemmas": [{"id": hypothesis_id, "name": target_declaration,
                                    "statement": title,
                                    "tactic_hint": "show the prefix is positive, then multiply its lower bound by the base"}],
                "recommended_module": "Continuum.Enumeration",
            }

        elif empirical_type in {"seven_digit_value_at_least_base_squared",
                                "seven_digit_decimal_value_at_least_hundred"}:
            return common | {
                "strategy_type": "Seven-Digit Two-Place Lower Bound",
                "core_insight": "The nonzero leading digit makes the prefix before the final two digits positive; two base multiplications give a base-squared lower bound.",
                "modular_lemmas": [{"id": hypothesis_id, "name": target_declaration,
                                    "statement": title,
                                    "tactic_hint": "bound the positive prefix, then specialize to base ten"}],
                "recommended_module": "Continuum.Enumeration",
            }

        elif empirical_type in {"seven_digit_value_exceeds_base",
                                "seven_digit_decimal_value_exceeds_ten"}:
            return common | {
                "strategy_type": "Seven-Digit Strict Lower Bound",
                "core_insight": (
                    "Combine the certified base lower bound with the nonzero final digit. "
                    "Equality to the base would force the remainder to be zero."
                ),
                "modular_lemmas": [{"id": hypothesis_id, "name": target_declaration,
                                    "statement": title,
                                    "tactic_hint": "exclude equality using the nonzero remainder, then specialize to decimal"}],
                "recommended_module": "Continuum.Enumeration",
            }

        elif empirical_type in {"seven_digit_fixed_digits_count",
                                "seven_digit_decimal_fixed_digits_count"}:
            return common | {
                "strategy_type": "Seven-Digit Fixed-Digits Count",
                "core_insight": (
                    "Mirror the valid four-digit prefix into a seven-digit palindrome. "
                    "The canonical list contains exactly that value; the decimal "
                    "successor specializes the base-wide theorem."
                ),
                "modular_lemmas": [{
                    "id": hypothesis_id,
                    "name": target_declaration,
                    "statement": title,
                    "tactic_hint": "simplify the singleton list; specialize base ten for the successor",
                }],
                "recommended_module": "Continuum.Enumeration",
            }

        elif empirical_type in {"six_digit_fixed_leading_middle_count",
                                "six_digit_decimal_fixed_leading_middle_count"}:
            return common | {
                "strategy_type": "Six-Digit Fixed-Leading-Middle Count",
                "core_insight": (
                    "The inner digit ranges over the base; six-digit constructor "
                    "injectivity gives distinct values. Specialize to base ten next."
                ),
                "modular_lemmas": [{
                    "id": hypothesis_id,
                    "name": target_declaration,
                    "statement": title,
                    "tactic_hint": "map a range through the injective six-digit constructor",
                }],
                "recommended_module": "Continuum.Enumeration",
            }

        elif empirical_type == "two_digit_fixed_leading_count":
            return common | {
                "strategy_type": "Base-Wide Two-Digit Fixed-Leading Count",
                "core_insight": "Fix the only free digit; the two-digit constructor forms a singleton list.",
                "modular_lemmas": [{
                    "id": hypothesis_id,
                    "name": target_declaration,
                    "statement": title,
                    "tactic_hint": "simp [twoDigitBaseFixedLeadingValues]",
                }],
                "recommended_module": "Continuum.Enumeration",
            }

        elif empirical_type == "three_digit_fixed_digits_count":
            return common | {
                "strategy_type": "Base-Wide Three-Digit Fixed-Digits Count",
                "core_insight": "Fix both free digits; the canonical constructor forms a singleton list.",
                "modular_lemmas": [{
                    "id": hypothesis_id,
                    "name": target_declaration,
                    "statement": title,
                    "tactic_hint": "simp [threeDigitFixedDigitsValues]",
                }],
                "recommended_module": "Continuum.Enumeration",
            }

        elif empirical_type == "four_digit_fixed_digits_count":
            return common | {
                "strategy_type": "Base-Wide Four-Digit Fixed-Digits Count",
                "core_insight": "Fix both free digits; the canonical constructor forms a singleton list.",
                "modular_lemmas": [{
                    "id": hypothesis_id,
                    "name": target_declaration,
                    "statement": title,
                    "tactic_hint": "simp [fourDigitFixedDigitsValues]",
                }],
                "recommended_module": "Continuum.Enumeration",
            }

        elif empirical_type == "five_digit_fixed_digits_count":
            return common | {
                "strategy_type": "Base-Wide Five-Digit Fixed-Digits Count",
                "core_insight": "Fix all three free digits; the canonical constructor forms a singleton list.",
                "modular_lemmas": [{
                    "id": hypothesis_id,
                    "name": target_declaration,
                    "statement": title,
                    "tactic_hint": "simp [fiveDigitFixedDigitsValues]",
                }],
                "recommended_module": "Continuum.Enumeration",
            }

        elif empirical_type == "six_digit_fixed_digits_count":
            return common | {
                "strategy_type": "Base-Wide Six-Digit Fixed-Digits Count",
                "core_insight": "Fix all three free digits; the canonical constructor forms a singleton list.",
                "modular_lemmas": [{
                    "id": hypothesis_id,
                    "name": target_declaration,
                    "statement": title,
                    "tactic_hint": "simp [sixDigitFixedDigitsValues]",
                }],
                "recommended_module": "Continuum.Enumeration",
            }

        elif empirical_type == "three_digit_decimal_fixed_middle_count":
            return common | {
                "strategy_type": "Decimal Three-Digit Fixed-Middle Count",
                "core_insight": (
                    "Enumerate nonzero leading digits while holding the middle digit fixed. "
                    "The certified leading-digit injectivity result gives nine distinct values."
                ),
                "modular_lemmas": [{
                    "id": hypothesis_id,
                    "name": target_declaration,
                    "statement": title,
                    "tactic_hint": "map List.range 9 and apply three_digit_leading_constructor_injective",
                }],
                "recommended_module": "Continuum.Enumeration",
            }

        elif empirical_type == "four_digit_decimal_fixed_inner_count":
            return common | {
                "strategy_type": "Decimal Four-Digit Fixed-Inner Count",
                "core_insight": (
                    "Enumerate nonzero leading digits with the inner digit fixed. "
                    "Four-digit constructor injectivity makes the nine values distinct."
                ),
                "modular_lemmas": [{
                    "id": hypothesis_id,
                    "name": target_declaration,
                    "statement": title,
                    "tactic_hint": "map List.range 9 and apply four_digit_palindrome_constructor_injective",
                }],
                "recommended_module": "Continuum.Enumeration",
            }

        elif empirical_type == "six_digit_decimal_fixed_inner_middle_count":
            return common | {
                "strategy_type": "Decimal Six-Digit Fixed-Inner-Middle Count",
                "core_insight": (
                    "Enumerate nonzero leading digits with inner and middle fixed. "
                    "Six-digit constructor injectivity gives nine distinct values."
                ),
                "modular_lemmas": [{
                    "id": hypothesis_id,
                    "name": target_declaration,
                    "statement": title,
                    "tactic_hint": "map List.range 9 and apply six_digit_palindrome_constructor_injective",
                }],
                "recommended_module": "Continuum.Enumeration",
            }

        elif empirical_type == "five_digit_decimal_fixed_inner_middle_count":
            return common | {
                "strategy_type": "Decimal Five-Digit Fixed-Inner-Middle Count",
                "core_insight": (
                    "Enumerate nonzero leading digits with inner and middle fixed. "
                    "Five-digit constructor injectivity gives nine distinct values."
                ),
                "modular_lemmas": [{
                    "id": hypothesis_id,
                    "name": target_declaration,
                    "statement": title,
                    "tactic_hint": "map List.range 9 and apply five_digit_palindrome_constructor_injective",
                }],
                "recommended_module": "Continuum.Enumeration",
            }

        elif empirical_type == "five_digit_decimal_fixed_outer_count":
            return common | {
                "strategy_type": "Decimal Five-Digit Fixed-Outer Count",
                "core_insight": (
                    "Specialize the certified base-b fixed-outer count at base 10. "
                    "The ten middle digits give distinct palindromes."
                ),
                "modular_lemmas": [{
                    "id": hypothesis_id,
                    "name": target_declaration,
                    "statement": title,
                    "tactic_hint": "simpa using five_digit_fixed_outer_count 10 leading inner",
                }],
                "recommended_module": "Continuum.Enumeration",
            }

        elif empirical_type == "six_digit_decimal_fixed_outer_count":
            return common | {
                "strategy_type": "Decimal Six-Digit Fixed-Outer Count",
                "core_insight": (
                    "Specialize the certified base-b fixed-outer count at base 10. "
                    "The ten core digits give distinct palindromes."
                ),
                "modular_lemmas": [{
                    "id": hypothesis_id,
                    "name": target_declaration,
                    "statement": title,
                    "tactic_hint": "simpa using six_digit_fixed_outer_count 10 leading inner",
                }],
                "recommended_module": "Continuum.Enumeration",
            }

        elif empirical_type == "three_digit_decimal_fixed_digits_count":
            return common | {
                "strategy_type": "Decimal Three-Digit Fixed-Digits Count",
                "core_insight": (
                    "The certified fixed-leading and fixed-middle counts identify the two free digits. "
                    "Fixing both leaves the singleton canonical constructor value."
                ),
                "modular_lemmas": [{
                    "id": hypothesis_id,
                    "name": target_declaration,
                    "statement": title,
                    "tactic_hint": "simp [threeDigitDecimalFixedDigitsValues]",
                }],
                "recommended_module": "Continuum.Enumeration",
            }

        elif empirical_type == "four_digit_decimal_fixed_digits_count":
            return common | {
                "strategy_type": "Decimal Four-Digit Fixed-Digits Count",
                "core_insight": (
                    "The certified fixed-leading and fixed-inner counts identify the two free digits. "
                    "Fixing both leaves the singleton canonical constructor value."
                ),
                "modular_lemmas": [{
                    "id": hypothesis_id,
                    "name": target_declaration,
                    "statement": title,
                    "tactic_hint": "simp [fourDigitDecimalFixedDigitsValues]",
                }],
                "recommended_module": "Continuum.Enumeration",
            }

        elif empirical_type == "five_digit_decimal_fixed_digits_count":
            return common | {
                "strategy_type": "Decimal Five-Digit Fixed-Digits Count",
                "core_insight": (
                    "The certified fixed-leading and fixed-outer results identify the free digits. "
                    "Fixing all three leaves the singleton canonical constructor value."
                ),
                "modular_lemmas": [{
                    "id": hypothesis_id,
                    "name": target_declaration,
                    "statement": title,
                    "tactic_hint": "simp [fiveDigitDecimalFixedDigitsValues]",
                }],
                "recommended_module": "Continuum.Enumeration",
            }

        elif empirical_type == "six_digit_decimal_fixed_digits_count":
            return common | {
                "strategy_type": "Decimal Six-Digit Fixed-Digits Count",
                "core_insight": (
                    "The certified fixed-leading and fixed-outer results identify the free digits. "
                    "Fixing all three leaves the singleton canonical constructor value."
                ),
                "modular_lemmas": [{
                    "id": hypothesis_id,
                    "name": target_declaration,
                    "statement": title,
                    "tactic_hint": "simp [sixDigitDecimalFixedDigitsValues]",
                }],
                "recommended_module": "Continuum.Enumeration",
            }

        elif empirical_type == "four_digit_decimal_fixed_leading_count":
            return common | {
                "strategy_type": "Decimal Four-Digit Fixed-Leading Count Specialization",
                "core_insight": (
                    "Specialize the certified fixed-leading four-digit count at base 10. "
                    "Each nonzero leading digit has ten distinct values."
                ),
                "modular_lemmas": [{
                    "id": hypothesis_id,
                    "name": target_declaration,
                    "statement": title,
                    "tactic_hint": "simpa using four_digit_fixed_leading_count 10 leading (by omega) hleading",
                }],
                "recommended_module": "Continuum.Enumeration",
            }

        elif empirical_type == "five_digit_decimal_fixed_leading_count":
            return common | {
                "strategy_type": "Decimal Five-Digit Fixed-Leading Count Specialization",
                "core_insight": (
                    "Specialize the certified fixed-leading five-digit count at base 10. "
                    "Each nonzero leading digit has 100 distinct values."
                ),
                "modular_lemmas": [{
                    "id": hypothesis_id,
                    "name": target_declaration,
                    "statement": title,
                    "tactic_hint": "simpa using five_digit_fixed_leading_count 10 leading (by omega) hleading",
                }],
                "recommended_module": "Continuum.Enumeration",
            }

        elif empirical_type == "six_digit_decimal_fixed_leading_count":
            return common | {
                "strategy_type": "Decimal Six-Digit Fixed-Leading Count Specialization",
                "core_insight": (
                    "Specialize the certified fixed-leading six-digit count at base 10. "
                    "Each nonzero leading digit has 100 distinct values."
                ),
                "modular_lemmas": [{
                    "id": hypothesis_id,
                    "name": target_declaration,
                    "statement": title,
                    "tactic_hint": "simpa using six_digit_fixed_leading_count 10 leading (by omega) hleading",
                }],
                "recommended_module": "Continuum.Enumeration",
            }

        elif empirical_type == "two_digit_decimal_palindrome_divisible_count":
            return common | {
                "strategy_type": "Decimal Two-Digit Divisibility Enumeration",
                "core_insight": (
                    "Inherit the certified nine-element no-duplicate count. "
                    "Every member comes from a nonzero decimal digit; apply the "
                    "certified two-digit divisibility theorem to its constructor value."
                ),
                "modular_lemmas": [{
                    "id": hypothesis_id,
                    "name": target_declaration,
                    "statement": title,
                    "tactic_hint": "List.mem_map.mp, two_digit_decimal_palindrome_count, two_digit_palindrome_div_11",
                }],
                "recommended_module": "Continuum.Enumeration",
            }

        elif empirical_type == "four_digit_decimal_palindrome_count":
            return common | {
                "strategy_type": "Decimal Four-Digit Count Specialization",
                "core_insight": (
                    "Specialize the certified four-digit count at base 10. "
                    "Simplify 10 times 9 to 90 and inherit no-duplicates."
                ),
                "modular_lemmas": [{
                    "id": hypothesis_id,
                    "name": target_declaration,
                    "statement": title,
                    "tactic_hint": "simpa using four_digit_palindrome_count 10 (by omega)",
                }],
                "recommended_module": "Continuum.Enumeration",
            }

        elif empirical_type == "six_digit_decimal_palindrome_divisible_count":
            return common | {
                "strategy_type": "Decimal Six-Digit Divisibility Enumeration",
                "core_insight": (
                    "Inherit the certified 900-element no-duplicate count. "
                    "Every member comes from the six-digit constructor; unfold that "
                    "constructor and apply the certified six-digit divisibility theorem."
                ),
                "modular_lemmas": [{
                    "id": hypothesis_id,
                    "name": target_declaration,
                    "statement": title,
                    "tactic_hint": "List.mem_map.mp, six_digit_decimal_palindrome_count, six_digit_palindrome_div_11",
                }],
                "recommended_module": "Continuum.Enumeration",
            }

        elif empirical_type == "four_digit_decimal_palindrome_divisible_count":
            return common | {
                "strategy_type": "Decimal Four-Digit Divisibility Enumeration",
                "core_insight": (
                    "Inherit the certified 90-element no-duplicate count. "
                    "Every member comes from the four-digit constructor; unfold that "
                    "constructor and apply the certified four-digit divisibility theorem."
                ),
                "modular_lemmas": [{
                    "id": hypothesis_id,
                    "name": target_declaration,
                    "statement": title,
                    "tactic_hint": "List.mem_map.mp, four_digit_decimal_palindrome_count, four_digit_palindrome_div_11",
                }],
                "recommended_module": "Continuum.Enumeration",
            }

        elif empirical_type == "six_digit_decimal_palindrome_count":
            return common | {
                "strategy_type": "Decimal Six-Digit Count Specialization",
                "core_insight": (
                    "Specialize the certified base-b six-digit count to base 10. "
                    "The length simplifies to 10 squared times 9 = 900, "
                    "and the no-duplicates conclusion is inherited directly."
                ),
                "modular_lemmas": [{
                    "id": hypothesis_id,
                    "name": target_declaration,
                    "statement": title,
                    "tactic_hint": "simpa using six_digit_palindrome_count 10 (by omega)",
                }],
                "recommended_module": "Continuum.Enumeration",
            }

        elif empirical_type == "six_digit_palindrome_count":
            return common | {
                "strategy_type": "Complete Six-Digit Enumeration",
                "core_insight": (
                    "Encode a nonzero leading digit and two arbitrary digits as one "
                    "offset in List.range (b * b * (b - 1)). Recover all three "
                    "digits using constructor injectivity, then reconstruct the "
                    "offset from quotient and remainder to establish Nodup."
                ),
                "modular_lemmas": [{
                    "id": hypothesis_id,
                    "name": target_declaration,
                    "statement": title,
                    "tactic_hint": "length by simp; pairwise_map and quotient/remainder recovery for Nodup",
                }],
                "recommended_module": "Continuum.Enumeration",
            }

        elif empirical_type == "five_digit_fixed_outer_count":
            return common | {
                "strategy_type": "Fixed-Outer Five-Digit Enumeration",
                "core_insight": (
                    "Map the five-digit constructor over List.range b with fixed valid "
                    "leading and inner digits. The list has length b, and the certified "
                    "constructor injectivity makes its middle-digit values distinct."
                ),
                "modular_lemmas": [{
                    "id": hypothesis_id,
                    "name": target_declaration,
                    "statement": title,
                    "tactic_hint": "length by simp; pairwise_map and fixed-outer injectivity for Nodup",
                }],
                "recommended_module": "Continuum.Enumeration",
            }

        elif empirical_type == "five_digit_fixed_leading_count":
            return common | {
                "strategy_type": "Fixed-Leading Five-Digit Enumeration",
                "core_insight": (
                    "Encode the inner and middle digits as quotient and remainder of an "
                    "offset in List.range (b * b). The list has length b squared. "
                    "Constructor injectivity recovers both digits, and quotient/remainder "
                    "reconstruction rules out collisions."
                ),
                "modular_lemmas": [{
                    "id": hypothesis_id,
                    "name": target_declaration,
                    "statement": title,
                    "tactic_hint": "length by simp; pairwise_map and quotient/remainder recovery for Nodup",
                }],
                "recommended_module": "Continuum.Enumeration",
            }

        elif empirical_type == "five_digit_palindrome_count":
            return common | {
                "strategy_type": "Complete Five-Digit Enumeration",
                "core_insight": (
                    "Encode valid leading, inner, and middle digits in one offset in "
                    "List.range (b * b * (b - 1)). Constructor injectivity recovers "
                    "the three digits. Two quotient/remainder reconstructions recover "
                    "the original offset and establish distinctness."
                ),
                "modular_lemmas": [{
                    "id": hypothesis_id,
                    "name": target_declaration,
                    "statement": title,
                    "tactic_hint": "length by simp; pairwise_map and two quotient/remainder reconstructions",
                }],
                "recommended_module": "Continuum.Enumeration",
            }

        elif empirical_type == "four_digit_fixed_leading_count":
            return common | {
                "strategy_type": "Fixed-Leading Four-Digit Enumeration",
                "core_insight": (
                    "Map the four-digit constructor over List.range b with a fixed valid "
                    "leading digit. The list has length b, and constructor injectivity "
                    "makes its values distinct."
                ),
                "modular_lemmas": [{
                    "id": hypothesis_id,
                    "name": target_declaration,
                    "statement": title,
                    "tactic_hint": "length by simp; pairwise_map and fixed-leading injectivity for Nodup",
                }],
                "recommended_module": "Continuum.Enumeration",
            }

        elif empirical_type == "four_digit_palindrome_count":
            return common | {
                "strategy_type": "Complete Four-Digit Enumeration",
                "core_insight": (
                    "Encode each valid leading and inner digit pair as one offset in "
                    "List.range (b * (b - 1)). Constructor injectivity separates the "
                    "values, and quotient and remainder recover distinct offsets."
                ),
                "modular_lemmas": [{
                    "id": hypothesis_id,
                    "name": target_declaration,
                    "statement": title,
                    "tactic_hint": "length by simp; pairwise_map and quotient/remainder recovery for Nodup",
                }],
                "recommended_module": "Continuum.Enumeration",
            }

        elif empirical_type == "two_digit_palindrome_count":
            return common | {
                "strategy_type": "Finite Enumeration and Injectivity",
                "core_insight": (
                    "Enumerate the nonzero base-b digits with List.range (b - 1), map the repeated-digit "
                    "constructor over that list, and combine preservation of list length with the established "
                    "injectivity theorem to prove the resulting values are distinct."
                ),
                "modular_lemmas": [
                    {
                        "id": hypothesis_id,
                        "name": "two_digit_palindrome_count",
                        "statement": "the canonical list has length b - 1 and contains no duplicates",
                        "tactic_hint": "simp for length; pairwise_map plus constructor injectivity for Nodup",
                    }
                ],
                "recommended_module": "Continuum.Enumeration",
            }

        elif empirical_type == "two_digit_constructor_injective":
            return common | {
                "strategy_type": "Factorization and Cancellation",
                "core_insight": (
                    "Rewrite b*d + d as (b + 1)*d. Since b + 1 is positive, equality of two "
                    "constructed values permits cancellation of the common factor."
                ),
                "modular_lemmas": [
                    {
                        "id": hypothesis_id,
                        "name": "two_digit_palindrome_constructor_injective",
                        "statement": "b*a + a = b*c + c → a = c for b ≥ 2",
                        "tactic_hint": "factor with Nat.add_mul, then apply Nat.mul_left_cancel",
                    }
                ],
                "recommended_module": "Continuum.Enumeration",
            }

        elif empirical_type == "carrieless_square_check":
            return common | {
                "strategy_type": "Polynomial Identity",
                "core_insight": (
                    "Expand (10^k + 1)^2 by the binomial identity. The result is "
                    "10^(2k) + 2*10^k + 1, whose separated coefficients explain the observed palindrome."
                ),
                "modular_lemmas": [
                    {
                        "id": hypothesis_id,
                        "name": "carrieless_square_identity",
                        "statement": "(10^k + 1)^2 = 10^(2*k) + 2*10^k + 1",
                        "tactic_hint": "ring",
                    }
                ],
                "recommended_module": "Continuum.Powers",
            }

        elif empirical_type == "single_digit_three_palindrome_sum":
            return common | {
                "strategy_type": "Constructive Additive Witness",
                "core_insight": (
                    "For a nonzero single digit n, choose the three palindromes n, 0, and 0. "
                    "The existing single-digit and zero lemmas certify the witnesses."
                ),
                "modular_lemmas": [
                    {
                        "id": hypothesis_id,
                        "name": "single_digit_sum_three_palindromes",
                        "statement": "0 < n < b → ∃ x y z, pal x ∧ pal y ∧ pal z ∧ n = x + y + z",
                        "tactic_hint": "refine witnesses n, 0, 0; omega",
                    }
                ],
                "recommended_module": "Continuum.Additive",
            }

        elif empirical_type == "even_length_divisibility" or "divisible by" in title.lower():
            return common | {
                "strategy_type": "Algebraic Parity Invariant",
                "core_insight": (
                    "In base 10, 10 ≡ -1 (mod 11). "
                    "Thus 10^k ≡ (-1)^k (mod 11). "
                    "For any number with digits [d_0, d_1, ..., d_{2m-1}], "
                    "the value modulo 11 is the alternating sum ∑ (-1)^i d_i. "
                    "Since the number is an even-length palindrome, digits pair up with opposite signs: "
                    "(-1)^i d_i + (-1)^{2m-1-i} d_{2m-1-i} = (-1)^i d_i - (-1)^i d_i = 0. "
                    "Hence n ≡ 0 (mod 11)."
                ),
                "modular_lemmas": [
                    {
                        "id": "LEMMA-001",
                        "name": "two_digit_palindrome_div_11",
                        "statement": "11 ∣ (10 * d + d)",
                        "tactic_hint": "omega / ring"
                    },
                    {
                        "id": "LEMMA-002",
                        "name": "four_digit_palindrome_div_11",
                        "statement": "11 ∣ (1000 * a + 100 * b + 10 * b + a)",
                        "tactic_hint": "omega / ring"
                    },
                    {
                        "id": "LEMMA-003",
                        "name": "six_digit_palindrome_div_11",
                        "statement": "11 ∣ (100000*a + 10000*b + 1000*c + 100*c + 10*b + a)",
                        "tactic_hint": "omega / ring"
                    },
                    {
                        "id": "LEMMA-004",
                        "name": "base_b_two_digit_div",
                        "statement": "(b + 1) ∣ (b * d + d)",
                        "tactic_hint": "omega / ring"
                    }
                ],
                "recommended_module": "Continuum.ParityDivisibility"
            }
        
        elif empirical_type == "single_digit_check" or hypothesis_id == "LEMMA-000":
            return common | {
                "strategy_type": "Direct Definition Unfolding",
                "core_insight": "A single digit list [d] has length 1. Its reverse is [d]. By definition, it is a palindrome.",
                "modular_lemmas": [
                    {
                        "id": "LEMMA-000",
                        "name": "single_digit_is_palindrome",
                        "statement": "0 < n < b → IsPalindrome b n",
                        "tactic_hint": "unfold IsPalindrome, simp, decide"
                    }
                ],
                "recommended_module": "Continuum.Common"
            }
        
        elif empirical_type == "even_length_palindromic_primes":
            return common | {
                "strategy_type": "Prime Divisor Elimination",
                "core_insight": (
                    "Use divisibility of even-length palindromes by b + 1. "
                    "Primality forces the palindrome to equal that divisor; in base 10 this is 11."
                ),
                "modular_lemmas": [
                    {
                        "id": "LEMMA-001",
                        "name": "two_digit_palindrome_div_11",
                        "statement": "11 ∣ (10 * d + d)",
                        "tactic_hint": "apply the custom IsPrime divisor characterization",
                    }
                ],
                "recommended_module": "Continuum.ParityDivisibility",
            }

        else:
            return common | {
                "strategy_type": "Generic Scaffolding",
                "core_insight": "Requires empirical observation decomposition.",
                "modular_lemmas": [],
                "recommended_module": f"Continuum.{target_module}" if target_module else None,
            }
