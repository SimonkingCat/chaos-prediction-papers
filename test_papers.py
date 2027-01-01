"""Check topic membership, pagination, search and the single-paper adapter."""
import json
import subprocess
import sys
import unittest

import papers


class CatalogTests(unittest.TestCase):
    def test_primary_topics(self):
        topics, entries = papers.load()
        self.assertEqual(set(entries), {p.name[:2] for p in papers.ROOT.glob("[0-9][0-9]-*") if p.is_dir()})
        self.assertEqual(set(entries), {i for group in topics.values() for i in group["papers"]})
        for key, topic in topics.items():
            self.assertEqual(list(papers.search(key)), topic["papers"])
        for num, entry in entries.items():
            self.assertEqual(papers.search(int(num))[num], entry)
            self.assertTrue((papers.ROOT / entry["folder"] / entry["check"]).is_file())

    def test_supplements(self):
        keys=list(papers.supplements())
        self.assertEqual(papers.supplements(keys[0]),papers.supplements("latest"))
        self.assertIn("r93",papers.supplements("三体"))
        self.assertIn("r93",papers.supplements("ATC"))
        self.assertEqual([k for k in papers.supplements("三体") if int(k[1:])<=92], ["r86","r85","r84","r83","r82","r81"])
        self.assertEqual([k for k in papers.supplements("ATC") if int(k[1:])<=92], ["r92","r91","r90","r89","r88","r87","r86","r85","r81"])
        self.assertFalse(papers.supplements("16"))
        for key in ("三体","latest",*keys):
            data = subprocess.check_output([sys.executable,"-B",str(papers.ROOT / "papers.py"),key,"--json"])
            self.assertEqual(json.loads(data),papers.search(key) if key=="三体" else papers.supplements(key))

    def test_acronym_search(self):
        for term in ("ATC", "atg", "SAC"):
            self.assertNotIn("35", papers.search(term))
            self.assertIn("r93", papers.supplements(term))
        self.assertIn("35", papers.search("batch"))

    def test_navigation(self):
        home=(papers.ROOT/"README.md").read_text()
        self.assertEqual(papers.current(home),home)
        listing=papers.supplement_index()
        for r in papers.supplements().values():
            self.assertIn(r["summary"],listing)
            self.assertIn(r["path"].removeprefix("supplements/"),listing)
        with self.assertRaises(ValueError):
            papers.current("no managed section")

    def test_volumes(self):
        _, entries = papers.load()
        for volume, begin, end in ((1, 3, 79), (2, 5, 126)):
            page = begin
            for p in entries.values():
                if p["volume"] == volume:
                    self.assertEqual(p["pages"][0], page)
                    page = p["pages"][1] + 1
            self.assertEqual(page, end + 1)

    def test_search(self):
        self.assertEqual(set(papers.search("三体")), {"01", "19"})
        self.assertEqual(papers.search("手术"), papers.search("action"))
        self.assertIn("01", papers.search("Newtonian"))
        self.assertEqual(papers.search("0000"), {})
        self.assertEqual(papers.search(1)["01"]["check"], "verify.py")
        self.assertEqual(papers.search("16")["16"]["topic"], "action")

    def test_cli_away_from_root(self):
        cmd = [sys.executable, "-B", str(papers.ROOT / "papers.py")]
        for args in (["16", "--json"], ["17", "--verify"], ["99", "--verify"]):
            r = subprocess.run(cmd + args, cwd=papers.ROOT / "guide", text=True, capture_output=True)
            if args[0] == "99":
                self.assertNotEqual(r.returncode, 0)
            else:
                self.assertEqual(r.returncode, 0, r.stderr)
                if args[1] == "--json":
                    self.assertEqual(json.loads(r.stdout), papers.search("16"))


if __name__ == "__main__":
    unittest.main()
