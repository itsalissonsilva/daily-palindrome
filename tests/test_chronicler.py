import json
import os
import tempfile
import unittest

from agents.chronicler import Chronicler


class ChroniclerTests(unittest.TestCase):
    def setUp(self):
        self.temp_dir = tempfile.TemporaryDirectory()
        self.dispatches = os.path.join(self.temp_dir.name, "dispatches")
        self.log_file = os.path.join(self.temp_dir.name, "logs", "events.jsonl")
        self.site = os.path.join(self.temp_dir.name, "site")
        self.chronicler = Chronicler(self.dispatches, self.log_file, self.site)

    def tearDown(self):
        self.temp_dir.cleanup()

    def test_volume_omits_metadata_banner_and_uses_main_findings(self):
        path = self.chronicler.publish_daily_article(
            cycle_number=1,
            theme="Palindromic Number Theory",
            certified_lemmas=[],
            empirical_results=[],
            open_conjectures=[],
            lead_theorem_code="",
            publication_date="2026-09-27",
        )
        with open(path, "r", encoding="utf-8") as article_file:
            article = article_file.read()
        self.assertEqual(os.path.basename(path), "volume_01_2026-09-27.md")
        self.assertIn("# The Daily Palindrome: Vol. 01", article)
        self.assertIn("## 1. Main Findings", article)
        self.assertNotIn("**Date:**", article)
        self.assertNotIn("**Theme:**", article)
        self.assertNotIn("**Executive Status:**", article)
        self.assertNotIn("Palindrome Continuum", article)
        self.assertIn("No new Lean declaration was certified", article)

        with open(os.path.join(self.site, "dispatches.json"), "r", encoding="utf-8") as index_file:
            index = json.load(index_file)
        self.assertEqual(index[0]["kind"], "volume")
        self.assertEqual(index[0]["label"], "Vol. 01")
        self.assertEqual(index[0]["status"], "Research update")

    def test_weekly_outlook_has_status_advancements_and_plan(self):
        path = self.chronicler.publish_weekly_outlook(
            {
                "current_cycle": 6,
                "frontier_count": 9,
                "proven_count": 7,
                "status_counts": {"CERTIFIED_PROVEN": 7, "PARTIAL_SORRY": 2},
                "advancements": [{"id": "LEMMA-001", "title": "Two-digit divisibility"}],
                "priorities": [{
                    "id": "CONJ-002",
                    "title": "Palindromic squares",
                    "action": "Replace the incomplete formal path",
                }],
            },
            publication_date="2026-09-27",
        )
        with open(path, "r", encoding="utf-8") as article_file:
            article = article_file.read()
        self.assertIn("# Weekly Research Outlook", article)
        self.assertIn("## Status Review", article)
        self.assertIn("## Certified Findings Reviewed", article)
        self.assertIn("## New Research Plan", article)
        self.assertNotIn("PARTIAL_SORRY", article)

        with open(os.path.join(self.site, "dispatches.json"), "r", encoding="utf-8") as index_file:
            index = json.load(index_file)
        self.assertEqual(index[0]["kind"], "weekly_outlook")
        self.assertEqual(index[0]["label"], "Weekly Outlook")
        self.assertEqual(index[0]["title"], "Weekly Research Outlook")

    def test_public_state_excludes_internal_telemetry(self):
        state_path = os.path.join(self.temp_dir.name, "pm_state.json")
        with open(state_path, "w", encoding="utf-8") as state_file:
            json.dump({
                "current_cycle": 2,
                "frontier": [{
                    "id": "ENUM-001", "title": "Count", "status": "CERTIFIED_PROVEN",
                    "module": "Enumeration", "lemma_name": "count", "dependencies": [],
                    "empirical_task": {"type": "count", "secret": "internal"},
                    "last_telemetry": {"certificate_id": "cert", "source_sha256": "private"},
                }],
                "proven_knowledge_base": ["ENUM-001"],
                "daily_cycles": [{
                    "cycle": 1, "certified_items": ["ENUM-001"],
                    "empirical_tests": 1, "article": "volume_01.md",
                    "run_id": "private",
                }],
            }, state_file)
        self.chronicler.sync_site_index()
        with open(os.path.join(self.site, "pm_state.json"), "r", encoding="utf-8") as public_file:
            public_state = json.load(public_file)
        self.assertEqual(public_state["frontier"][0]["last_telemetry"],
                         {"certificate_id": "cert"})
        self.assertEqual(public_state["frontier"][0]["empirical_task"],
                         {"type": "count"})
        self.assertNotIn("run_id", public_state["daily_cycles"][0])
        self.assertNotIn("source_sha256", public_state["frontier"][0]["last_telemetry"])

    def test_checked_in_articles_and_site_copy_contract(self):
        repository_root = os.path.dirname(os.path.dirname(__file__))
        with open(os.path.join(repository_root, "site", "index.html"), "r", encoding="utf-8") as site_file:
            site = site_file.read()
        self.assertNotIn("Status: Certified in Lean 4", site)
        self.assertNotIn("0 <code>sorry</code> declarations", site)
        self.assertIn("Recent Volumes", site)
        self.assertIn("An autonomous research web blog", site)
        self.assertIn(".kernel-status", site)
        self.assertIn("display: none", site)
        self.assertNotIn('id="nav-blackboard"', site)
        for role, detail in (
            ("Proof Strategist", "Decomposition"),
            ("Formalizer", "Lean 4 Kernel"),
            ("Chronicler", "Daily Synthesizer"),
        ):
            self.assertIn(f">{role}</a><br>({detail})", site)

        dispatch_dir = os.path.join(repository_root, "dispatches")
        for filename in os.listdir(dispatch_dir):
            if not filename.endswith(".md"):
                continue
            with open(os.path.join(dispatch_dir, filename), "r", encoding="utf-8") as article_file:
                article = article_file.read()
            if filename.startswith("volume_"):
                self.assertRegex(article, r"^# The Daily Palindrome(?: —|:) Vol\.")
                self.assertIn("## 1. Main Findings", article)
            elif filename.startswith("launch_"):
                self.assertTrue(article.startswith("# Launch\n"))
            self.assertNotIn("**Executive Status:**", article)
            self.assertNotIn("0 unclosed goals", article)
            self.assertNotIn("Palindrome Continuum", article)

        with open(
            os.path.join(repository_root, "site", "blackboard", "index.html"),
            "r",
            encoding="utf-8",
        ) as blackboard_file:
            blackboard = blackboard_file.read()
        self.assertIn("Expandable agent dependency graph", blackboard)
        self.assertIn('data-testid="expand-all"', blackboard)
        self.assertIn("button.dataset.testid = `agent-${agent.id}`", blackboard)
        self.assertIn("public state only", blackboard)


if __name__ == "__main__":
    unittest.main()
