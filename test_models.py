"""Run with python3 -B -m unittest -v test_models. Python 3.10+."""
import contextlib
from fractions import Fraction as Q
import io
from pathlib import Path
import runpy
import unittest

from models import aligned_exit, coupled_bits, threshold_recovery


class ModelsTest(unittest.TestCase):
    def test_deadlines(self):
        from models import horizon
        r=horizon()
        self.assertEqual(r["immediate_cost"],6)
        self.assertFalse(r["can_wait"])
        self.assertLess(Q(r["deadline_interval"][1]),Q(r["prediction_interval"][0]))
        self.assertTrue(horizon(budget=7,tolerance="0.00044")["can_wait"])
        self.assertFalse(horizon(budget=6,tolerance="0.00044")["can_wait"])
        self.assertIsNone(horizon(tolerance="0.00039")["prediction_interval"])
        self.assertEqual(horizon(alpha=0)["prediction_interval"],["1/64","1/64"])
        for kw in (dict(alpha="2"),dict(tolerance="1/0"),dict(budget=True)):
            with self.assertRaises(ValueError):
                horizon(**kw)

    def test_inverse(self):
        from models import inverse
        self.assertEqual(inverse()["immediate_costs"],[6])
        self.assertEqual(inverse("0.011")["immediate_costs"],[5,6])
        self.assertGreater(Q(inverse()["minimum_lead"]),Q("0.0043359959981"))
        for t in (0,"1/64","1/0",0.011):
            with self.assertRaises(ValueError):
                inverse(t)

    def test_fold(self):
        from models import fold
        self.assertEqual(fold()["deadline"],[4,4])
        self.assertEqual(fold(budget="3/10")["deadline"],[5,5])
        self.assertTrue(fold(day=6)["already_unsafe"])
        self.assertEqual(fold(h=0)["minimum_cost"],["0","0"])
        for kw in (dict(a=1),dict(end=-1),dict(budget="1/0"),dict(day=8)):
            with self.assertRaises(ValueError):
                fold(**kw)

    def test_core12(self):
        from models import core12
        rows=core12()["extensions"]
        self.assertEqual([r["partitions"] for r in rows],[3001,1452,662,582,243,139,158,0])
        self.assertEqual([r["mixed"] for r in rows],[352,352,0,0,0,0,0,0])
        self.assertEqual(core12()["three_bit_basis"],[35,411,29])

    def test_clock3(self):
        from models import clock3
        plan=clock3()
        self.assertEqual(sum(t for t,_ in plan["blocks"]),10000)
        self.assertEqual(plan["worst_prefix_excess"],"49")
        for h,w in [(0,1),(True,1),(1,-1),(1,0),(1,"1/0")]:
            with self.assertRaises(ValueError):
                clock3(h,w)

    def test_price7(self):
        from models import price7
        self.assertEqual(price7()["price"],"7")
        for k,v in [(4,"29/4"),(5,"32/5"),(6,"6")]:
            self.assertEqual(price7(k,period="full")["price"],v)
        self.assertEqual(price7(menu="joint",period="full")["price"],"45/7")
        self.assertEqual(price7(menu="joint",period=4)["price"],"27/4")
        self.assertEqual(price7(period=4)["price"],"13/2")
        self.assertEqual(price7(6,period=3)["price"],"19/3")
        for kw in (dict(labels=3),dict(write=-1),dict(period=0),dict(menu="both"),dict(write=0.5)):
            with self.assertRaises(ValueError):
                price7(**kw)

    def test_limit7(self):
        from models import limit7
        self.assertEqual(limit7()["reads"],"27/4")
        self.assertEqual(limit7(5)["reads"],"7")
        self.assertEqual(limit7(6,1)["reads"],"6")
        self.assertIsNone(limit7(4)["reads"])
        with self.assertRaises(ValueError):
            limit7(6,-1)

    def test_tree9(self):
        from models import tree9
        out=tree9([0]*512)
        self.assertEqual(len(out["masks"]),130)
        self.assertFalse(out["separation"])
        with self.assertRaises(ValueError):
            tree9([4]*512)

    def test_core9(self):
        from models import core9
        ans=core9([15,496,126,511])
        self.assertEqual(ans["pairs"],1)
        self.assertTrue(all(r["read_mask"].bit_count()<=3 for r in ans["rows"]))
        self.assertIsNone(core9(list(range(512)))["basis"])
        with self.assertRaises(ValueError):
            core9([512])

    def test_lifetime7(self):
        from models import lifetime7
        for k,h in [(5,8),(6,7),(7,6),(8,6)]:
            item=lifetime7("single",k)
            self.assertEqual(item["cap"],h)
            self.assertEqual(sum(r["rewrite"] for r in item["worst"]["trace"]),h)
        self.assertEqual(lifetime7("joint",5)["cap"],9)
        self.assertIsNone(lifetime7("single",4)["cap"])
        with self.assertRaises(ValueError):
            lifetime7("single",3)

    def test_clock10(self):
        from models import clock10
        self.assertEqual(clock10()["policy_cost"],19)
        self.assertIsNone(clock10()["bound"])
        self.assertEqual(clock10(period=6)["denominator"],3)
        self.assertEqual(clock10(period=5)["denominator"],5)
        self.assertEqual(clock10(labels=4)["bound"],1)
        with self.assertRaises(ValueError):
            clock10(period=0)

    def test_few(self):
        from models import few
        self.assertEqual(few([7,56,448,511])["depth"],3)
        self.assertFalse(few([7,56,448,511],2,[2]*4)["feasible"])
        self.assertTrue(few([3,5,6,7,15],3,[1]*5)["feasible"])
        self.assertEqual(few([3,5,6],2)["depth"],0)
        self.assertEqual(few([1<<500],0)["depth"],1)
        for a in (([1]*5,2),([0],False),([] ,1),([7],1,[-1])):
            with self.assertRaises(ValueError):
                few(*a)

    def test_renewal(self):
        from models import renewal
        a=renewal()
        self.assertEqual((a["one_bit"],a["fixed"],a["adaptive"]),(72,72,60))
        self.assertEqual(renewal(3,0)["fixed"],6)
        self.assertIsNone(renewal(2,2)["minimum_labels_for_saving"])
        with self.assertRaises(ValueError):
            renewal(0,1)

    def test_shock7(self):
        from models import shock7
        self.assertEqual(shock7([5],32)["rate"],1)
        self.assertEqual(shock7([39])["rate"],0)
        self.assertEqual(shock7([1,4,8])["minimum_bounded_labels"],5)
        self.assertEqual(shock7([1,4,8],5)["policy_bound"],10)
        self.assertEqual(shock7(period=2)["denominator"],1)
        self.assertEqual(shock7()["denominator"],2)
        self.assertTrue(shock7(labels=5,period=2)["bounded"])
        for a in (([128],),([1],3),([5],5,2),(None,4,0)):
            with self.assertRaises(ValueError):
                shock7(*a)

    def test_exchange(self):
        from models import exchange, reuse
        self.assertEqual([exchange([8,4,2],85,b)["gates"] for b in range(14,19)], [82,74,70,68,67])
        self.assertEqual(exchange([8],45,9,labels=300)["gates"],44)
        self.assertEqual(exchange([8],45,9)["gates"],36)
        self.assertIsNone(exchange([8],45,7))
        self.assertIsNone(exchange([8],45,9,reads=44))
        self.assertEqual(reuse(60,[1]*8,1,59)["net_saved"],413)
        self.assertEqual(reuse(60,[100,1],1,60)["min_paid"]["total"],62)
        self.assertEqual(reuse(60,[1]*8,0,60)["net_saved"],0)
        for inputs in (([0],4,1),([2],2,7),([],20,5),([2],5,1.0)):
            with self.assertRaises(ValueError):
                exchange(*inputs)

    def test_gap(self):
        from models import gap
        for b,raw,length,reads in ((2,False,490078,40),(3,False,47,4),
                                   (4,True,48,4),(5,True,69,4)):
            d = gap(b,raw)
            self.assertEqual((d["inputs"],d["online"],d["affine"]),(length,reads,reads+1))
        for args in ((1,False),(2,True),(3,True),(4,1),(True,False)):
            with self.assertRaises(ValueError):
                gap(*args)

    def test_refresh(self):
        from models import refresh
        a = refresh()
        self.assertEqual((a["baseline"],a["cost"],a["writes"],a["period"]),(600,252,6,4))
        self.assertEqual(refresh(rate=0)["writes"],1)
        self.assertEqual(refresh(horizon=1)["writes"],0)
        self.assertEqual(refresh(write=132,horizon=10**24)["saved"],0)
        self.assertEqual(refresh(bits=0)["cost"],600)
        with self.assertRaises(ValueError):
            refresh(rate=25)

    def test_memory7(self):
        from models import memory7
        self.assertEqual([memory7(p)["frozen_labels"] for p in range(1,11)],
                         [None,None,None,5,5,None,5,4,4,4])
        self.assertEqual(memory7()["two_bit_initial_reads"],5)
        a,b = memory7(1,[5],3),memory7(8,[5],3)
        self.assertTrue(a["rewrite"])
        self.assertFalse(b["rewrite"])
        self.assertEqual(a["next_open"],b["next_open"])
        self.assertEqual(memory7(10**40,[],10**50)["next_open"],list(range(1,8)))
        for args in ((0,), (2,[8]), (1,[2,2]), (None,None,3)):
            with self.assertRaises(ValueError):
                memory7(*args)

    def test_multibit(self):
        from models import multibit
        self.assertEqual([multibit(7,b)["online"] for b in range(22)],
                         [729,243,81,27,10,2,2,2] + [1]*13 + [0])
        self.assertEqual([multibit(7,b)["nonlinear_gain"] for b in range(23)],
                         [0]*5 + [1] + [0]*17)
        self.assertEqual(multibit(999,5)["marginal"], 1000)
        case = multibit()
        self.assertEqual((case["generation"],case["affine_generation"]), (732,727))
        self.assertEqual(case["break_even_versus_given_affine"], 5)
        for args in ((6,5), (7,-1), (7,True), (7.5,5)):
            with self.assertRaises(ValueError):
                multibit(*args)

    def test_forecast7(self):
        from models import forecast7
        from supplements.decision.snapshot import F, START
        self.assertEqual([forecast7(p,1)["after"] for p in range(6)], [5,4,4,3,3,3])
        for p in range(6):
            for b in range(6):
                for x in START:
                    y = forecast7(p,b,[i+1 for i in range(7) if not (x>>i&1)])
                    self.assertEqual(y["next_open"],[i+1 for i in range(7) if F[x]>>i&1])
                    self.assertLessEqual(len(y["paths"][0]), p)
                    self.assertLessEqual(len(y["paths"][1]), y["after"])
        for closed in ([1,1],[0],[1,2,3],[False]):
            with self.assertRaises(ValueError):
                forecast7(closed=closed)

    def test_joint(self):
        from models import joint_rescue
        ans = joint_rescue(g=1,b=2,gate="1/4",bit="1/3")
        self.assertEqual((ans["elapsed"],ans["fee"],ans["sites"]),("11/12",18,[3,4,5]))
        self.assertEqual(sum(p["count"] for p in ans["plans"].values()),29)
        self.assertEqual(joint_rescue(g=1,b=2,gate="1/3",bit="1/3")["fee"],22)
        self.assertEqual(joint_rescue(g=2,b=2,m=3,error=9,start=1)["fee"],26)
        self.assertEqual(joint_rescue(g=3,b=2,m=3,error=9,start=1)["fee"],24)
        self.assertIsNone(joint_rescue(error=4))
        self.assertIsNone(joint_rescue(start=3))
        for args in (dict(q=4),dict(b=4),dict(read=-1),dict(bit=0.5),dict(bit="1/0")):
            with self.assertRaises(ValueError):
                joint_rescue(**args)

    def test_exit(self):
        expected = ["1/2", "1/4", "1/4", "1/8", "1/8", "1/16", "1/16"]
        self.assertEqual([aligned_exit(k)["min_error"] for k in range(7)], expected)
        self.assertEqual(aligned_exit(100000)["log2_min_error"], -50001)
        with self.assertRaises(ValueError):
            aligned_exit(-1)

    def test_coupled_paper_examples(self):
        channels = [("4/29", "1/64", "1/48")] * 2 + [("32/253", "1/512", "1/48")]
        for reports, bits in [(101, 136), (1001, 1336), (1000000, 1333334)]:
            self.assertEqual(coupled_bits(reports, "1/8", channels)["min_bits"], bits)
        with self.assertRaises(ValueError):
            coupled_bits(101, "507/4048", channels)

    def test_coupled_boundaries(self):
        self.assertEqual(coupled_bits(5, "57/64", [(1, 0, "-1/4")])["min_bits"], 3)
        self.assertEqual(coupled_bits(5, "505/512", [(1, 0, 0)])["min_bits"], 2)
        self.assertEqual(coupled_bits(5, "5/4", [(1, "-1/4", 0)])["min_bits"], 0)
        for e, b in [("15/16", 0), ("127/128", 0), ("1/8", 0), (1, "1/3"), (0.99, 0)]:
            with self.assertRaises(ValueError):
                coupled_bits(5, e, [(1, 0, b)])

    def test_recovery_paper_example(self):
        output = threshold_recovery([(1, 200000, 200000), (3, 200000, 200000)],
                                    600000, 500000, 100, 250, 80000000, 100)
        self.assertEqual(output["loss_date"], 5000)
        self.assertEqual(output["plan_now"]["cost"], 40000000)
        self.assertEqual(output["plan_now"]["runs"], [dict(steps=1000, protect_first=200)])
        self.assertEqual(output["latest_waits"], 1000)
        self.assertEqual(output["plan_after_wait"]["cost"], 80000000)
        self.assertEqual(output["min_fixed_stations"], 6000)

    def test_recovery_edges(self):
        def network(active, budget):
            return threshold_recovery([(1, 4, 4)], 5, active, 2, 3, budget)
        self.assertEqual(network(1, 100)["loss_date"], 0)
        self.assertIsNone(network(1, 100)["plan_now"])
        self.assertIsNone(network(5, 0)["loss_date"])
        self.assertEqual(network(5, 0)["plan_now"]["cost"], 0)
        self.assertIsNone(network(2, 26)["latest_waits"])
        self.assertEqual(network(2, 27)["latest_waits"], 0)
        with self.assertRaises(ValueError):
            threshold_recovery([(3, 1, 1)], 4, 0, 1, 2, 10)

    def test_against_original_checker(self):
        path = Path(__file__).resolve().parent / "15-intervention" / "check.py"
        with contextlib.redirect_stdout(io.StringIO()):
            original = runpy.run_path(str(path))
        for loss, cap in [(1, 3), (2, 3), (3, 7), (4, 6)]:
            for active in range(loss, 20):
                for horizon in (1, 2, 4, 9):
                    out = threshold_recovery([(1, 8, 8)], 20, active, loss, cap, 160, horizon)
                    self.assertEqual(out["min_fixed_stations"], original["stations"](20-loss, loss, horizon))
                    costs = [original["optimum"](20-a, loss, cap)
                             for a in range(active, loss-1, -loss)]
                    self.assertEqual(out["plan_now"]["cost"], costs[0])
                    latest = max((t for t, cost in enumerate(costs) if cost <= 160), default=None)
                    self.assertEqual(out["latest_waits"], latest)
                    if latest is not None:
                        self.assertEqual(out["plan_after_wait"]["cost"], costs[latest])


class ThreeBodyChecks(unittest.TestCase):
    def test_serial(self):
        from models import serial_rescue
        for mode, k, cost in (("fixed", 4, 24), ("prefix", 2, 18), ("probe", 3, 20)):
            self.assertEqual(serial_rescue(mode, "1/3")["cost"], cost)
            self.assertEqual(serial_rescue(mode, Q(1, 2*k)-Q(1, 10000), "1/2")["cost"], 18)
            self.assertGreater(serial_rescue(mode, Q(1, 2*k), "1/2")["cost"], 18)
        self.assertEqual(serial_rescue("prefix", 1)["cost"], 42)
        self.assertEqual(serial_rescue("prefix", "5/4")["cost"], 47)
        for mode, threshold in (("fixed","3/4"), ("probe","3/4"), ("prefix","4/3")):
            self.assertIsNone(serial_rescue(mode, threshold)["cost"])
            self.assertIsNone(serial_rescue(mode, 0, 3)["cost"])
        for bad in (-1, 0.5, True, "1/0"):
            with self.assertRaises(ValueError):
                serial_rescue("prefix", bad)
        with self.assertRaises(ValueError):
            serial_rescue("other", 0)

    def test_direction(self):
        from models import three_direction
        pair=[(1,0,0,"-1/2500","-1/100"),(0,1,0,0,0)]
        self.assertEqual(three_direction(pair)["min_cost"],6)
        self.assertEqual(three_direction(pair,wait="1/64")["cost_status"],"infeasible")
        self.assertFalse(three_direction(pair,5)["within_budget"])
        with self.assertRaises(ValueError):
            three_direction([(0,0,0,0,0)])

    def test_box(self):
        from models import three_body
        r = three_body()
        self.assertEqual(r["min_cost"],6)
        self.assertEqual([Q(v)*2**25 for v in r["deadline_interval"]],[189021,189022])
        self.assertTrue(r["feasible_at_wait"])
        r = three_body(wait="1/128")
        self.assertEqual(r["cost_status"],"infeasible")
        self.assertFalse(r["feasible_at_wait"])
        self.assertTrue(r["feasible_at_zero"])

    def test_cells(self):
        from models import three_body
        self.assertEqual(three_body(3,"0","0")["min_cost"],3)
        self.assertEqual(three_body(position=0,wait="1/128")["min_cost"],8)
        self.assertIsNone(three_body(budget=4, velocity=0)["deadline_interval"])
        self.assertEqual(three_body(20,"-0.00042","-0.011")["cap"],8)
        for bad in [dict(position="0.000421"),dict(velocity="-1/5"),dict(wait="1/60"),
                    dict(position=0.0), dict(budget=-1)]:
            with self.assertRaises(ValueError):
                three_body(**bad)


if __name__ == "__main__":
    unittest.main()
