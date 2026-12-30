import copy
import json
import os
import tempfile
import unittest
from types import SimpleNamespace
from unittest.mock import patch

from agents.formalizer import Formalizer
from agents.pm import DEFAULT_CURRICULUM, ItemStatus, ProjectManager
from agents.strategist import ProofStrategist


class ProjectManagerTests(unittest.TestCase):
    def test_lychrel_dependency_and_proof_target(self):
        by_id = {item["id"]: item for item in DEFAULT_CURRICULUM["frontier"]}
        self.assertEqual(by_id["LYC-001"]["dependencies"], ["DEF-001"])
        self.assertEqual(by_id["LYC-002"]["dependencies"], ["LYC-001"])
        plan = ProofStrategist().decompose("LYC-001", by_id["LYC-001"])
        self.assertEqual(plan["recommended_module"], "Continuum.ReverseAdd")
        self.assertEqual(plan["target_declaration"], "decimal_hits_below_196")

    def test_seven_digit_base_squared_bound_curriculum_and_strategy(self):
        by_id = {item["id"]: item for item in DEFAULT_CURRICULUM["frontier"]}
        self.assertEqual(by_id["ENUM-075"]["dependencies"], ["ENUM-073"])
        self.assertEqual(by_id["ENUM-076"]["dependencies"], ["ENUM-075"])
        plan = ProofStrategist().decompose("ENUM-075", by_id["ENUM-075"])
        self.assertEqual(plan["target_declaration"], "seven_digit_value_at_least_base_squared")
        self.assertEqual(plan["strategy_type"], "Seven-Digit Two-Place Lower Bound")

    def test_seven_digit_strict_bound_curriculum_and_strategy(self):
        by_id = {item["id"]: item for item in DEFAULT_CURRICULUM["frontier"]}
        self.assertEqual(by_id["ENUM-073"]["dependencies"], ["ENUM-071", "ENUM-067"])
        self.assertEqual(by_id["ENUM-074"]["dependencies"], ["ENUM-073"])
        plan = ProofStrategist().decompose("ENUM-073", by_id["ENUM-073"])
        self.assertEqual(plan["target_declaration"], "seven_digit_value_exceeds_base")
        self.assertEqual(plan["strategy_type"], "Seven-Digit Strict Lower Bound")

    def test_seven_digit_lower_bound_curriculum_and_strategy(self):
        by_id = {item["id"]: item for item in DEFAULT_CURRICULUM["frontier"]}
        self.assertEqual(by_id["ENUM-071"]["dependencies"], ["ENUM-069"])
        self.assertEqual(by_id["ENUM-072"]["dependencies"], ["ENUM-071"])
        plan = ProofStrategist().decompose("ENUM-071", by_id["ENUM-071"])
        self.assertEqual(plan["target_declaration"], "seven_digit_value_at_least_base")

    def test_seven_digit_positive_curriculum_and_strategy(self):
        by_id = {item["id"]: item for item in DEFAULT_CURRICULUM["frontier"]}
        self.assertEqual(by_id["ENUM-069"]["dependencies"], ["ENUM-067"])
        self.assertEqual(by_id["ENUM-070"]["dependencies"], ["ENUM-069"])
        plan = ProofStrategist().decompose("ENUM-069", by_id["ENUM-069"])
        self.assertEqual(plan["target_declaration"], "seven_digit_value_positive")

    def test_seven_digit_nonzero_curriculum_and_strategy(self):
        by_id = {item["id"]: item for item in DEFAULT_CURRICULUM["frontier"]}
        self.assertEqual(by_id["ENUM-067"]["dependencies"], ["ENUM-065"])
        self.assertEqual(by_id["ENUM-068"]["dependencies"], ["ENUM-067"])
        plan = ProofStrategist().decompose("ENUM-067", by_id["ENUM-067"])
        self.assertEqual(plan["target_declaration"], "seven_digit_last_digit_nonzero")

    def test_seven_digit_last_digit_curriculum_and_strategy(self):
        by_id = {item["id"]: item for item in DEFAULT_CURRICULUM["frontier"]}
        self.assertEqual(by_id["ENUM-065"]["dependencies"], ["ENUM-063"])
        self.assertEqual(by_id["ENUM-066"]["dependencies"], ["ENUM-065"])
        plan = ProofStrategist().decompose("ENUM-065", by_id["ENUM-065"])
        self.assertEqual(plan["target_declaration"], "seven_digit_last_digit")

    def test_seven_digit_curriculum_and_strategy(self):
        by_id = {item["id"]: item for item in DEFAULT_CURRICULUM["frontier"]}
        self.assertEqual(by_id["ENUM-063"]["dependencies"], ["ENUM-062", "ENUM-047"])
        self.assertEqual(by_id["ENUM-064"]["dependencies"], ["ENUM-063"])
        plan = ProofStrategist().decompose("ENUM-063", by_id["ENUM-063"])
        self.assertEqual(plan["target_declaration"], "seven_digit_fixed_digits_count")
        self.assertEqual(plan["recommended_module"], "Continuum.Enumeration")

    def setUp(self):
        self.temp_dir = tempfile.TemporaryDirectory()
        self.state_path = os.path.join(self.temp_dir.name, "state.json")
        self.manager = ProjectManager(self.state_path)

    def tearDown(self):
        self.temp_dir.cleanup()

    def test_deferred_and_failed_items_are_not_actionable(self):
        self.manager.state = copy.deepcopy(DEFAULT_CURRICULUM)
        self.manager.state["frontier"][0]["status"] = ItemStatus.CERTIFIED_PROVEN.value
        self.manager.state["proven_knowledge_base"] = ["DEF-001"]
        self.manager.state["frontier"][1]["status"] = ItemStatus.FAILED_RETRYABLE.value
        ready_ids = {item["id"] for item in self.manager.get_low_hanging_fruit()}
        self.assertNotIn("LEMMA-000", ready_ids)
        self.assertNotIn("CONJ-002", ready_ids)

    def test_retry_is_explicit(self):
        item = self.manager.get_item("DEF-001")
        item["status"] = ItemStatus.FAILED_RETRYABLE.value
        self.manager.retry_item("DEF-001")
        self.assertEqual(item["status"], ItemStatus.QUEUED.value)

    def test_invalid_transition_is_rejected(self):
        with self.assertRaises(ValueError):
            self.manager.mark_item("DEF-001", ItemStatus.CERTIFIED_PROVEN.value)

    def test_unknown_dependency_is_rejected(self):
        state = copy.deepcopy(DEFAULT_CURRICULUM)
        state["frontier"][0]["dependencies"] = ["MISSING"]
        with self.assertRaises(ValueError):
            ProjectManager.validate_state(state)

    def test_dependency_cycle_is_rejected(self):
        state = copy.deepcopy(DEFAULT_CURRICULUM)
        state["frontier"][0]["dependencies"] = ["LEMMA-000"]
        with self.assertRaises(ValueError):
            ProjectManager.validate_state(state)

    def test_save_is_valid_json(self):
        self.manager.save_state()
        with open(self.state_path, "r", encoding="utf-8") as state_file:
            saved = json.load(state_file)
        self.assertEqual(saved["schema_version"], 1)

    def test_weekly_outlook_summarizes_advancements_and_priorities(self):
        state = copy.deepcopy(DEFAULT_CURRICULUM)
        state["frontier"][0]["status"] = ItemStatus.CERTIFIED_PROVEN.value
        state["proven_knowledge_base"] = ["DEF-001"]
        state["frontier"][1]["status"] = ItemStatus.FAILED_RETRYABLE.value
        self.manager.state = state

        outlook = self.manager.build_weekly_outlook()

        self.assertEqual(outlook["proven_count"], 1)
        self.assertEqual(outlook["advancements"][0]["id"], "DEF-001")
        self.assertEqual(outlook["priorities"][0]["id"], "LEMMA-001")
        self.assertIn("FAILED_RETRYABLE", outlook["status_counts"])


class StrategyTests(unittest.TestCase):
    def test_strategy_identifies_exact_configured_target(self):
        item = copy.deepcopy(DEFAULT_CURRICULUM["frontier"][1])
        strategy = ProofStrategist().decompose(item["id"], item)
        self.assertEqual(strategy["strategy_type"], "Direct Definition Unfolding")
        self.assertEqual(strategy["target_module"], "Common")
        self.assertEqual(strategy["target_declaration"], "single_digit_is_palindrome")

    def test_new_frontier_items_have_specific_proof_strategies(self):
        strategist = ProofStrategist()
        by_id = {item["id"]: item for item in DEFAULT_CURRICULUM["frontier"]}
        powers = copy.deepcopy(by_id["CONJ-002"])
        additive = copy.deepcopy(by_id["CONJ-003"])
        enumeration = copy.deepcopy(by_id["ENUM-001"])
        counting = copy.deepcopy(by_id["ENUM-002"])
        three_digit = copy.deepcopy(by_id["ENUM-003"])
        middle_injective = copy.deepcopy(by_id["ENUM-004"])
        leading_injective = copy.deepcopy(by_id["ENUM-005"])
        fixed_leading_count = copy.deepcopy(by_id["ENUM-006"])
        complete_count = copy.deepcopy(by_id["ENUM-007"])
        four_digit = copy.deepcopy(by_id["ENUM-008"])
        four_digit_count = copy.deepcopy(by_id["ENUM-009"])
        complete_four_digit_count = copy.deepcopy(by_id["ENUM-010"])
        five_digit = copy.deepcopy(by_id["ENUM-011"])
        fixed_outer = copy.deepcopy(by_id["ENUM-012"])
        fixed_five_digit = copy.deepcopy(by_id["ENUM-013"])
        complete_five_digit = copy.deepcopy(by_id["ENUM-014"])
        six_digit = copy.deepcopy(by_id["ENUM-015"])
        fixed_six_digit = copy.deepcopy(by_id["ENUM-016"])
        fixed_leading_six_digit = copy.deepcopy(by_id["ENUM-017"])
        complete_six_digit = copy.deepcopy(by_id["ENUM-018"])

        powers_strategy = strategist.decompose(powers["id"], powers)
        additive_strategy = strategist.decompose(additive["id"], additive)
        enumeration_strategy = strategist.decompose(enumeration["id"], enumeration)
        counting_strategy = strategist.decompose(counting["id"], counting)
        three_digit_strategy = strategist.decompose(three_digit["id"], three_digit)
        middle_strategy = strategist.decompose(middle_injective["id"], middle_injective)
        leading_strategy = strategist.decompose(leading_injective["id"], leading_injective)
        fixed_count_strategy = strategist.decompose(fixed_leading_count["id"], fixed_leading_count)
        complete_count_strategy = strategist.decompose(complete_count["id"], complete_count)
        four_digit_strategy = strategist.decompose(four_digit["id"], four_digit)
        four_digit_count_strategy = strategist.decompose(four_digit_count["id"], four_digit_count)
        complete_four_digit_strategy = strategist.decompose(
            complete_four_digit_count["id"], complete_four_digit_count
        )
        five_digit_strategy = strategist.decompose(five_digit["id"], five_digit)
        fixed_outer_strategy = strategist.decompose(fixed_outer["id"], fixed_outer)
        fixed_five_digit_strategy = strategist.decompose(fixed_five_digit["id"], fixed_five_digit)
        complete_five_digit_strategy = strategist.decompose(
            complete_five_digit["id"], complete_five_digit
        )
        six_digit_strategy = strategist.decompose(six_digit["id"], six_digit)
        fixed_six_digit_strategy = strategist.decompose(fixed_six_digit["id"], fixed_six_digit)
        fixed_leading_six_digit_strategy = strategist.decompose(
            fixed_leading_six_digit["id"], fixed_leading_six_digit
        )
        complete_six_digit_strategy = strategist.decompose(
            complete_six_digit["id"], complete_six_digit
        )
        decimal_six_digit = copy.deepcopy(by_id["ENUM-019"])
        decimal_six_digit_strategy = strategist.decompose(
            decimal_six_digit["id"], decimal_six_digit
        )
        decimal_divisible = copy.deepcopy(by_id["ENUM-020"])
        decimal_divisible_strategy = strategist.decompose(
            decimal_divisible["id"], decimal_divisible
        )

        self.assertEqual(powers_strategy["strategy_type"], "Polynomial Identity")
        self.assertEqual(powers_strategy["target_declaration"], "carrieless_square_identity")
        self.assertEqual(additive_strategy["strategy_type"], "Constructive Additive Witness")
        self.assertEqual(additive_strategy["target_declaration"], "single_digit_sum_three_palindromes")
        self.assertEqual(enumeration_strategy["strategy_type"], "Factorization and Cancellation")
        self.assertEqual(
            enumeration_strategy["target_declaration"],
            "two_digit_palindrome_constructor_injective",
        )
        self.assertEqual(counting_strategy["strategy_type"], "Finite Enumeration and Injectivity")
        self.assertEqual(counting_strategy["target_declaration"], "two_digit_palindrome_count")
        self.assertEqual(three_digit_strategy["strategy_type"], "Modular Digit Recovery")
        self.assertEqual(
            three_digit_strategy["target_declaration"],
            "three_digit_palindrome_constructor_injective",
        )
        self.assertEqual(middle_strategy["strategy_type"], "Fixed-Leading Corollary")
        self.assertEqual(
            middle_strategy["target_declaration"],
            "three_digit_middle_constructor_injective",
        )
        self.assertEqual(leading_strategy["strategy_type"], "Fixed-Middle Corollary")
        self.assertEqual(
            leading_strategy["target_declaration"],
            "three_digit_leading_constructor_injective",
        )
        self.assertEqual(fixed_count_strategy["strategy_type"], "Fixed-Leading Finite Enumeration")
        self.assertEqual(fixed_count_strategy["target_declaration"], "three_digit_fixed_leading_count")
        self.assertEqual(complete_count_strategy["strategy_type"], "Complete Three-Digit Enumeration")
        self.assertEqual(complete_count_strategy["target_declaration"], "three_digit_palindrome_count")
        self.assertEqual(four_digit_strategy["strategy_type"], "Four-Digit Modular Recovery")
        self.assertEqual(
            four_digit_strategy["target_declaration"],
            "four_digit_palindrome_constructor_injective",
        )
        self.assertEqual(by_id["ENUM-009"]["dependencies"], ["ENUM-008"])
        self.assertEqual(four_digit_count_strategy["strategy_type"], "Fixed-Leading Four-Digit Enumeration")
        self.assertEqual(four_digit_count_strategy["target_declaration"], "four_digit_fixed_leading_count")
        self.assertEqual(by_id["ENUM-010"]["dependencies"], ["ENUM-009"])
        self.assertEqual(complete_four_digit_strategy["strategy_type"], "Complete Four-Digit Enumeration")
        self.assertEqual(complete_four_digit_strategy["target_declaration"], "four_digit_palindrome_count")
        self.assertEqual(by_id["ENUM-011"]["dependencies"], ["ENUM-010"])
        self.assertEqual(five_digit_strategy["strategy_type"], "Five-Digit Modular Recovery")
        self.assertEqual(
            five_digit_strategy["target_declaration"],
            "five_digit_palindrome_constructor_injective",
        )
        self.assertEqual(by_id["ENUM-012"]["dependencies"], ["ENUM-011"])
        self.assertEqual(fixed_outer_strategy["strategy_type"], "Fixed-Outer Five-Digit Enumeration")
        self.assertEqual(fixed_outer_strategy["target_declaration"], "five_digit_fixed_outer_count")
        self.assertEqual(by_id["ENUM-013"]["dependencies"], ["ENUM-012"])
        self.assertEqual(fixed_five_digit_strategy["strategy_type"], "Fixed-Leading Five-Digit Enumeration")
        self.assertEqual(fixed_five_digit_strategy["target_declaration"], "five_digit_fixed_leading_count")
        self.assertEqual(by_id["ENUM-014"]["dependencies"], ["ENUM-013"])
        self.assertEqual(complete_five_digit_strategy["strategy_type"], "Complete Five-Digit Enumeration")
        self.assertEqual(complete_five_digit_strategy["target_declaration"], "five_digit_palindrome_count")
        self.assertEqual(by_id["ENUM-015"]["dependencies"], ["ENUM-014"])
        self.assertEqual(six_digit_strategy["strategy_type"], "Six-Digit Modular Recovery")
        self.assertEqual(
            six_digit_strategy["target_declaration"],
            "six_digit_palindrome_constructor_injective",
        )
        self.assertEqual(by_id["ENUM-016"]["dependencies"], ["ENUM-015"])
        self.assertEqual(fixed_six_digit_strategy["strategy_type"], "Fixed-Outer Six-Digit Enumeration")
        self.assertEqual(fixed_six_digit_strategy["target_declaration"], "six_digit_fixed_outer_count")
        self.assertEqual(by_id["ENUM-017"]["dependencies"], ["ENUM-016"])
        self.assertEqual(fixed_leading_six_digit_strategy["strategy_type"], "Fixed-Leading Six-Digit Enumeration")
        self.assertEqual(fixed_leading_six_digit_strategy["target_declaration"], "six_digit_fixed_leading_count")
        self.assertEqual(by_id["ENUM-018"]["dependencies"], ["ENUM-017"])
        self.assertEqual(complete_six_digit_strategy["strategy_type"], "Complete Six-Digit Enumeration")
        self.assertEqual(complete_six_digit_strategy["target_declaration"], "six_digit_palindrome_count")
        self.assertEqual(by_id["ENUM-019"]["dependencies"], ["ENUM-018"])
        self.assertEqual(decimal_six_digit_strategy["target_declaration"],
                         "six_digit_decimal_palindrome_count")
        self.assertEqual(by_id["ENUM-020"]["dependencies"], ["ENUM-019", "LEMMA-003"])
        self.assertEqual(decimal_divisible_strategy["target_declaration"],
                         "six_digit_decimal_palindrome_divisible_count")
        self.assertEqual(decimal_divisible_strategy["recommended_module"],
                         "Continuum.Enumeration")
        decimal_four_digit = copy.deepcopy(by_id["ENUM-021"])
        decimal_four_digit_strategy = strategist.decompose(
            decimal_four_digit["id"], decimal_four_digit)
        self.assertEqual(decimal_four_digit_strategy["target_declaration"],
                         "four_digit_decimal_palindrome_count")
        self.assertEqual(decimal_four_digit_strategy["recommended_module"],
                         "Continuum.Enumeration")
        self.assertEqual(by_id["ENUM-021"]["dependencies"], ["ENUM-010"])
        self.assertEqual(by_id["ENUM-022"]["dependencies"],
                         ["ENUM-021", "LEMMA-002"])
        decimal_four_digit_divisible = copy.deepcopy(by_id["ENUM-022"])
        decimal_four_digit_divisible_strategy = strategist.decompose(
            decimal_four_digit_divisible["id"], decimal_four_digit_divisible)
        self.assertEqual(decimal_four_digit_divisible_strategy["target_declaration"],
                         "four_digit_decimal_palindrome_divisible_count")
        self.assertEqual(decimal_four_digit_divisible_strategy["recommended_module"],
                         "Continuum.Enumeration")
        decimal_two_digit = copy.deepcopy(by_id["ENUM-023"])
        decimal_two_digit_strategy = strategist.decompose(
            decimal_two_digit["id"], decimal_two_digit)
        self.assertEqual(decimal_two_digit_strategy["target_declaration"],
                         "two_digit_decimal_palindrome_count")
        self.assertEqual(decimal_two_digit_strategy["recommended_module"],
                         "Continuum.Enumeration")
        self.assertEqual(by_id["ENUM-023"]["dependencies"], ["ENUM-002"])
        self.assertEqual(by_id["ENUM-024"]["dependencies"],
                         ["ENUM-023", "LEMMA-001"])
        decimal_two_digit_divisible = copy.deepcopy(by_id["ENUM-024"])
        decimal_two_digit_divisible_strategy = strategist.decompose(
            decimal_two_digit_divisible["id"], decimal_two_digit_divisible)
        self.assertEqual(decimal_two_digit_divisible_strategy["target_declaration"],
                         "two_digit_decimal_palindrome_divisible_count")
        self.assertEqual(decimal_two_digit_divisible_strategy["recommended_module"],
                         "Continuum.Enumeration")
        decimal_three_digit = copy.deepcopy(by_id["ENUM-025"])
        decimal_three_digit_strategy = strategist.decompose(
            decimal_three_digit["id"], decimal_three_digit)
        self.assertEqual(decimal_three_digit_strategy["target_declaration"],
                         "three_digit_decimal_palindrome_count")
        self.assertEqual(decimal_three_digit_strategy["recommended_module"],
                         "Continuum.Enumeration")
        self.assertEqual(by_id["ENUM-025"]["dependencies"], ["ENUM-007"])
        self.assertEqual(by_id["ENUM-026"]["dependencies"],
                         ["ENUM-025", "ENUM-014"])
        decimal_five_digit = copy.deepcopy(by_id["ENUM-026"])
        decimal_five_digit_strategy = strategist.decompose(
            decimal_five_digit["id"], decimal_five_digit)
        self.assertEqual(decimal_five_digit_strategy["target_declaration"],
                         "five_digit_decimal_palindrome_count")
        self.assertEqual(decimal_five_digit_strategy["recommended_module"],
                         "Continuum.Enumeration")
        decimal_fixed_leading = copy.deepcopy(by_id["ENUM-027"])
        fixed_leading_strategy = strategist.decompose(
            decimal_fixed_leading["id"], decimal_fixed_leading)
        self.assertEqual(fixed_leading_strategy["target_declaration"],
                         "five_digit_decimal_fixed_leading_count")
        self.assertEqual(fixed_leading_strategy["recommended_module"],
                         "Continuum.Enumeration")
        self.assertEqual(by_id["ENUM-027"]["dependencies"],
                         ["ENUM-013", "ENUM-026"])
        self.assertEqual(by_id["ENUM-028"]["dependencies"],
                         ["ENUM-027", "ENUM-017"])
        six_digit_fixed_leading = copy.deepcopy(by_id["ENUM-028"])
        six_digit_strategy = strategist.decompose(
            six_digit_fixed_leading["id"], six_digit_fixed_leading)
        self.assertEqual(six_digit_strategy["target_declaration"],
                         "six_digit_decimal_fixed_leading_count")
        self.assertEqual(six_digit_strategy["recommended_module"],
                         "Continuum.Enumeration")
        self.assertEqual(by_id["ENUM-029"]["dependencies"],
                         ["ENUM-006", "ENUM-025"])
        self.assertEqual(by_id["ENUM-030"]["dependencies"],
                         ["ENUM-029", "ENUM-009"])
        three_digit_fixed_leading = copy.deepcopy(by_id["ENUM-029"])
        three_digit_strategy = strategist.decompose(
            three_digit_fixed_leading["id"], three_digit_fixed_leading)
        self.assertEqual(three_digit_strategy["target_declaration"],
                         "three_digit_decimal_fixed_leading_count")
        self.assertEqual(three_digit_strategy["recommended_module"],
                         "Continuum.Enumeration")
        four_digit_fixed_leading = copy.deepcopy(by_id["ENUM-030"])
        four_digit_strategy = strategist.decompose(
            four_digit_fixed_leading["id"], four_digit_fixed_leading)
        self.assertEqual(four_digit_strategy["target_declaration"],
                         "four_digit_decimal_fixed_leading_count")
        self.assertEqual(four_digit_strategy["recommended_module"],
                         "Continuum.Enumeration")
        self.assertEqual(by_id["ENUM-031"]["dependencies"], ["ENUM-023", "ENUM-030"])
        fixed_two_digit = copy.deepcopy(by_id["ENUM-031"])
        fixed_two_digit_strategy = strategist.decompose(fixed_two_digit["id"], fixed_two_digit)
        self.assertEqual(fixed_two_digit_strategy["target_declaration"],
                         "two_digit_decimal_fixed_leading_count")
        self.assertEqual(fixed_two_digit_strategy["recommended_module"],
                         "Continuum.Enumeration")
        self.assertEqual(by_id["ENUM-032"]["dependencies"],
                         ["ENUM-031", "ENUM-005", "ENUM-025"])
        fixed_middle = copy.deepcopy(by_id["ENUM-032"])
        fixed_middle_strategy = strategist.decompose(fixed_middle["id"], fixed_middle)
        self.assertEqual(fixed_middle_strategy["target_declaration"],
                         "three_digit_decimal_fixed_middle_count")
        self.assertEqual(fixed_middle_strategy["recommended_module"],
                         "Continuum.Enumeration")
        self.assertEqual(by_id["ENUM-033"]["dependencies"],
                         ["ENUM-032", "ENUM-008", "ENUM-021"])
        fixed_inner = copy.deepcopy(by_id["ENUM-033"])
        fixed_inner_strategy = strategist.decompose(fixed_inner["id"], fixed_inner)
        self.assertEqual(fixed_inner_strategy["target_declaration"],
                         "four_digit_decimal_fixed_inner_count")
        self.assertEqual(fixed_inner_strategy["recommended_module"],
                         "Continuum.Enumeration")
        self.assertEqual(by_id["ENUM-034"]["dependencies"],
                         ["ENUM-033", "ENUM-011", "ENUM-026"])
        fixed_pair = copy.deepcopy(by_id["ENUM-034"])
        fixed_pair_strategy = strategist.decompose(fixed_pair["id"], fixed_pair)
        self.assertEqual(fixed_pair_strategy["target_declaration"],
                         "five_digit_decimal_fixed_inner_middle_count")
        self.assertEqual(fixed_pair_strategy["recommended_module"],
                         "Continuum.Enumeration")
        self.assertEqual(by_id["ENUM-035"]["dependencies"],
                         ["ENUM-034", "ENUM-015", "ENUM-028"])
        fixed_six = copy.deepcopy(by_id["ENUM-035"])
        fixed_six_strategy = strategist.decompose(fixed_six["id"], fixed_six)
        self.assertEqual(fixed_six_strategy["target_declaration"],
                         "six_digit_decimal_fixed_inner_middle_count")
        self.assertEqual(fixed_six_strategy["recommended_module"],
                         "Continuum.Enumeration")
        self.assertEqual(by_id["ENUM-036"]["dependencies"],
                         ["ENUM-012", "ENUM-027", "ENUM-035"])
        fixed_outer = copy.deepcopy(by_id["ENUM-036"])
        fixed_outer_strategy = strategist.decompose(fixed_outer["id"], fixed_outer)
        self.assertEqual(fixed_outer_strategy["target_declaration"],
                         "five_digit_decimal_fixed_outer_count")
        self.assertEqual(fixed_outer_strategy["recommended_module"],
                         "Continuum.Enumeration")
        self.assertEqual(by_id["ENUM-037"]["dependencies"],
                         ["ENUM-036", "ENUM-016", "ENUM-035"])
        fixed_outer_six = copy.deepcopy(by_id["ENUM-037"])
        fixed_outer_six_strategy = strategist.decompose(fixed_outer_six["id"], fixed_outer_six)
        self.assertEqual(fixed_outer_six_strategy["target_declaration"],
                         "six_digit_decimal_fixed_outer_count")
        self.assertEqual(fixed_outer_six_strategy["recommended_module"],
                         "Continuum.Enumeration")
        self.assertEqual(by_id["ENUM-038"]["dependencies"],
                         ["ENUM-029", "ENUM-032"])
        fixed_digits = strategist.decompose("ENUM-038", by_id["ENUM-038"])
        self.assertEqual(fixed_digits["target_declaration"],
                         "three_digit_decimal_fixed_digits_count")
        self.assertEqual(fixed_digits["recommended_module"],
                         "Continuum.Enumeration")
        self.assertEqual(by_id["ENUM-039"]["dependencies"],
                         ["ENUM-038", "ENUM-030", "ENUM-033"])
        fixed_digits_four = strategist.decompose("ENUM-039", by_id["ENUM-039"])
        self.assertEqual(fixed_digits_four["target_declaration"],
                         "four_digit_decimal_fixed_digits_count")
        self.assertEqual(fixed_digits_four["recommended_module"],
                         "Continuum.Enumeration")
        self.assertEqual(by_id["ENUM-040"]["dependencies"],
                         ["ENUM-039", "ENUM-034", "ENUM-036"])
        fixed_digits_five = strategist.decompose("ENUM-040", by_id["ENUM-040"])
        self.assertEqual(fixed_digits_five["target_declaration"],
                         "five_digit_decimal_fixed_digits_count")
        self.assertEqual(fixed_digits_five["recommended_module"],
                         "Continuum.Enumeration")
        self.assertEqual(by_id["ENUM-041"]["dependencies"],
                         ["ENUM-040", "ENUM-035", "ENUM-037"])
        fixed_digits_six = strategist.decompose("ENUM-041", by_id["ENUM-041"])
        self.assertEqual(fixed_digits_six["target_declaration"],
                         "six_digit_decimal_fixed_digits_count")
        self.assertEqual(fixed_digits_six["recommended_module"],
                         "Continuum.Enumeration")
        self.assertEqual(by_id["ENUM-042"]["dependencies"],
                         ["ENUM-005", "ENUM-032", "ENUM-041"])
        fixed_middle_general = strategist.decompose("ENUM-042", by_id["ENUM-042"])
        self.assertEqual(fixed_middle_general["target_declaration"],
                         "three_digit_fixed_middle_count")
        self.assertEqual(fixed_middle_general["strategy_type"],
                         "Fixed-Middle Base Enumeration")
        self.assertEqual(by_id["ENUM-043"]["dependencies"],
                         ["ENUM-042", "ENUM-008", "ENUM-033"])
        fixed_inner_general = strategist.decompose("ENUM-043", by_id["ENUM-043"])
        self.assertEqual(fixed_inner_general["target_declaration"],
                         "four_digit_fixed_inner_count")
        self.assertEqual(fixed_inner_general["strategy_type"],
                         "Fixed-Inner Base Enumeration")
        self.assertEqual(by_id["ENUM-044"]["dependencies"], ["ENUM-042", "ENUM-038"])
        fixed_digits_general = strategist.decompose("ENUM-044", by_id["ENUM-044"])
        self.assertEqual(fixed_digits_general["target_declaration"],
                         "three_digit_fixed_digits_count")
        self.assertEqual(fixed_digits_general["strategy_type"],
                         "Base-Wide Three-Digit Fixed-Digits Count")
        self.assertEqual(by_id["ENUM-045"]["dependencies"],
                         ["ENUM-044", "ENUM-043", "ENUM-039"])
        fixed_digits_four = strategist.decompose("ENUM-045", by_id["ENUM-045"])
        self.assertEqual(fixed_digits_four["target_declaration"],
                         "four_digit_fixed_digits_count")
        self.assertEqual(fixed_digits_four["strategy_type"],
                         "Base-Wide Four-Digit Fixed-Digits Count")
        self.assertEqual(by_id["ENUM-046"]["dependencies"],
                         ["ENUM-045", "ENUM-040", "ENUM-034"])
        fixed_digits_five = strategist.decompose("ENUM-046", by_id["ENUM-046"])
        self.assertEqual(fixed_digits_five["target_declaration"],
                         "five_digit_fixed_digits_count")
        self.assertEqual(fixed_digits_five["strategy_type"],
                         "Base-Wide Five-Digit Fixed-Digits Count")
        self.assertEqual(by_id["ENUM-047"]["dependencies"],
                         ["ENUM-046", "ENUM-041", "ENUM-035"])
        fixed_digits_six = strategist.decompose("ENUM-047", by_id["ENUM-047"])
        self.assertEqual(fixed_digits_six["target_declaration"],
                         "six_digit_fixed_digits_count")
        self.assertEqual(fixed_digits_six["strategy_type"],
                         "Base-Wide Six-Digit Fixed-Digits Count")
        self.assertEqual(by_id["ENUM-048"]["dependencies"],
                         ["ENUM-001", "ENUM-031"])
        fixed_leading_two = strategist.decompose("ENUM-048", by_id["ENUM-048"])
        self.assertEqual(fixed_leading_two["target_declaration"],
                         "two_digit_fixed_leading_count")
        self.assertEqual(fixed_leading_two["strategy_type"],
                         "Base-Wide Two-Digit Fixed-Leading Count")
        self.assertEqual(by_id["ENUM-049"]["dependencies"],
                         ["ENUM-048", "ENUM-034", "ENUM-011"])
        fixed_inner_middle = strategist.decompose("ENUM-049", by_id["ENUM-049"])
        self.assertEqual(fixed_inner_middle["target_declaration"],
                         "five_digit_fixed_inner_middle_count")
        self.assertEqual(fixed_inner_middle["strategy_type"],
                         "Base-Wide Five-Digit Fixed-Inner-Middle Count")
        self.assertEqual(by_id["ENUM-050"]["dependencies"],
                         ["ENUM-049", "ENUM-047", "ENUM-015"])
        fixed_six_inner_middle = strategist.decompose("ENUM-050", by_id["ENUM-050"])
        self.assertEqual(fixed_six_inner_middle["target_declaration"],
                         "six_digit_fixed_inner_middle_count")
        self.assertEqual(by_id["ENUM-051"]["dependencies"], ["ENUM-050", "ENUM-028"])
        fixed_inner_six = strategist.decompose("ENUM-051", by_id["ENUM-051"])
        self.assertEqual(fixed_inner_six["target_declaration"],
                         "six_digit_fixed_inner_count")
        self.assertEqual(fixed_inner_six["strategy_type"],
                         "Base-Wide Six-Digit Fixed-Inner Count")
        self.assertEqual(by_id["ENUM-052"]["dependencies"], ["ENUM-049", "ENUM-051"])
        fixed_inner_five = strategist.decompose("ENUM-052", by_id["ENUM-052"])
        self.assertEqual(fixed_inner_five["target_declaration"],
                         "five_digit_fixed_inner_count")
        self.assertEqual(fixed_inner_five["strategy_type"],
                         "Base-Wide Five-Digit Fixed-Inner Count")
        self.assertEqual(by_id["ENUM-053"]["dependencies"], ["ENUM-052", "ENUM-046"])
        fixed_middle_five = strategist.decompose("ENUM-053", by_id["ENUM-053"])
        self.assertEqual(fixed_middle_five["target_declaration"],
                         "five_digit_fixed_middle_count")
        self.assertEqual(fixed_middle_five["strategy_type"],
                         "Base-Wide Five-Digit Fixed-Middle Count")
        self.assertEqual(by_id["ENUM-054"]["dependencies"], ["ENUM-053", "ENUM-050"])
        fixed_middle_six = strategist.decompose("ENUM-054", by_id["ENUM-054"])
        self.assertEqual(fixed_middle_six["target_declaration"],
                         "six_digit_fixed_middle_count")
        self.assertEqual(fixed_middle_six["strategy_type"],
                         "Base-Wide Six-Digit Fixed-Middle Count")
        self.assertEqual(by_id["ENUM-055"]["dependencies"], ["ENUM-053", "ENUM-026"])
        decimal_middle = strategist.decompose("ENUM-055", by_id["ENUM-055"])
        self.assertEqual(decimal_middle["target_declaration"],
                         "five_digit_decimal_fixed_middle_count")
        self.assertEqual(decimal_middle["strategy_type"],
                         "Decimal Fixed-Middle Specialization")
        self.assertEqual(by_id["ENUM-056"]["dependencies"],
                         ["ENUM-055", "ENUM-054", "ENUM-019"])
        decimal_six_middle = strategist.decompose("ENUM-056", by_id["ENUM-056"])
        self.assertEqual(decimal_six_middle["target_declaration"],
                         "six_digit_decimal_fixed_middle_count")
        self.assertEqual(decimal_six_middle["strategy_type"],
                         "Decimal Fixed-Middle Specialization")
        self.assertEqual(by_id["ENUM-057"]["dependencies"], ["ENUM-052", "ENUM-056"])
        decimal_inner = strategist.decompose("ENUM-057", by_id["ENUM-057"])
        self.assertEqual(decimal_inner["target_declaration"],
                         "five_digit_decimal_fixed_inner_count")
        self.assertEqual(decimal_inner["strategy_type"],
                         "Decimal Fixed-Inner Specialization")
        self.assertEqual(by_id["ENUM-058"]["dependencies"], ["ENUM-051", "ENUM-057"])


class FormalizerInputTests(unittest.TestCase):
    def test_exact_probe_uses_compiled_module_after_baseline_build(self):
        with tempfile.TemporaryDirectory() as root:
            os.makedirs(os.path.join(root, "Continuum"))
            with open(os.path.join(root, "Continuum", "Example.lean"), "w", encoding="utf-8") as source:
                source.write("namespace Continuum\ntheorem example : True := trivial\nend Continuum\n")
            with open(os.path.join(root, "lean-toolchain"), "w", encoding="utf-8") as toolchain:
                toolchain.write("leanprover/lean4:v4.34.0")
            output = "Continuum.example : True\n'Continuum.example' depends on axioms: []"
            with patch.object(Formalizer, "_run_lean_command", return_value=SimpleNamespace(
                stdout=output, stderr="", returncode=0
            )) as run:
                result = Formalizer(root).verify_lemma("Example", "example")
            self.assertTrue(result["verified"])
            self.assertEqual(run.call_count, 1)
            self.assertEqual(run.call_args.args[0][:3], ["lake", "env", "lean"])
            self.assertIn(".continuum_verify_", run.call_args.args[0][3])

    def test_exact_probe_rejects_source_with_sorry(self):
        with tempfile.TemporaryDirectory() as root:
            os.makedirs(os.path.join(root, "Continuum"))
            with open(os.path.join(root, "Continuum", "Example.lean"), "w", encoding="utf-8") as source:
                source.write("namespace Continuum\ntheorem example : True := by sorry\nend Continuum\n")
            with patch.object(Formalizer, "_run_lean_command") as run:
                result = Formalizer(root).verify_lemma("Example", "example")
            self.assertEqual(result["status"], "PARTIAL_SORRY")
            run.assert_not_called()

    def test_lean_subprocess_uses_utf8_with_replacement(self):
        with patch("agents.formalizer.subprocess.run") as run:
            run.return_value = SimpleNamespace(stdout="", stderr="", returncode=0)
            result = Formalizer("formal").lake_build()

        self.assertTrue(result["success"])
        self.assertEqual(run.call_args.kwargs["encoding"], "utf-8")
        self.assertEqual(run.call_args.kwargs["errors"], "replace")

    def test_lean_identifier_injection_is_rejected(self):
        result = Formalizer("formal").verify_lemma("Common", "x\n#eval 1")
        self.assertFalse(result["verified"])
        self.assertEqual(result["status"], "ERROR")


if __name__ == "__main__":
    unittest.main()
