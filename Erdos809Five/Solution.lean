module

public import Solution.Upper
public import Solution.Lower

/-!
# The strong chromatic number at one edge above the Mantel bound for five-cycles

We prove the result attributed to Erdős and Simonovits in §4 of S. A. Burr, P. Erdős,
R. L. Graham and V. T. Sós, [Maximal antiramsey graphs and the strong chromatic number](
https://users.renyi.hu/~p_erdos/1989-10.pdf), J. Graph Theory 13 (1989), 263–282.

The upper bound uses their star colouring. For the lower bound, triangle removal in a
tripartite graph built from coloured edges shows that every neighbourhood is sparse.
A maximum cut then has few missing edges. Counting colours in rectangles rules out
all but one internal edge per side. The exact count uses a row of the cut and three
additional colours, even if one cross-edge is absent.
-/

@[expose] public section

namespace Erdos809Five

open SimpleGraph Filter

/-- The exact five-cycle result of Erdős and Simonovits, reported by
Burr, Erdős, Graham and Sós (1989), §4. -/
theorem erdos_809.variants.five_cycle :
    ∀ᶠ n in atTop, strongChromaticNum (cycleGraph 5) n (n ^ 2 / 4 + 1) = n / 2 + 3 := by
  filter_upwards [lower, eventually_ge_atTop 4] with n hl hn
  let S := {r | ∃ G : SimpleGraph (Fin n), G.edgeSet.ncard = n ^ 2 / 4 + 1 ∧
    ∃ c : G.EdgeLabeling (Fin r), ∀ f : (cycleGraph 5).Copy G, IsRainbow f.toHom c}
  have h : n / 2 + 3 ∈ S := upper hn
  obtain ⟨G, he, c, hc⟩ := Nat.sInf_mem (show S.Nonempty from ⟨_, h⟩)
  exact le_antisymm (Nat.sInf_le h) (hl _ G he c hc)

end Erdos809Five
