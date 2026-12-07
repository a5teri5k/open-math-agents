import Mathlib

/-!
# OEIS A360917: longest induced path in the grid graph P_4 X P_n

Source: https://oeis.org/A360917 (OEIS Foundation, CC BY-SA 4.0).
Formalization: AI-generated with Claude Code (model claude-opus-5-5), submitted by @a5teri5k.

Entry A360917, offset 1: array read by antidiagonals, T(m,n) is the number of vertices in the
longest induced path in the grid graph P_m X P_n.
Comments section, from M. F. Hasler, Jul 13 2026: T(1,n) = n, T(2,n) = floor((3*n+1)/2),
T(3,n) = 2*n + 2 - [n < 6], and T(4,n) = A047408(n+1) - [n = 4] (conjectured), with Iverson
bracket [.] = 1 if true, 0 else.

Formalization notes:
* Only the row m = 4 is marked as conjectured in the entry, so `main` states that row alone,
  for every n >= 1 (the entry's offset).
* The grid graph P_m X P_n is the box (Cartesian) product of the path graphs on m and n
  vertices, `pathGraph m □ pathGraph n`, on `Fin m × Fin n`.
* An induced path with k vertices is a vertex set S whose induced subgraph is isomorphic to the
  path graph on k vertices; T(m,n) is the largest such k. The set of such k is nonempty
  (k = 0, S empty) and bounded by m * n, so `sSup` is the maximum.
* A047408 is the list of numbers congruent to 1, 4 or 6 mod 8, in increasing order, offset 1;
  so A047408(n+1) is `Nat.nth` of that predicate at the 0-based index n.
* Sanity check (not part of the file): a brute-force search over induced paths gives
  T(4,n) = 4, 6, 9, 11, 14, 17, 20 for n = 1..7, as in the entry, and A047408(n+1) - [n = 4]
  gives the same values.
-/

namespace OMA.S_oeis_a360917

open SimpleGraph

/-- The grid graph `P_m X P_n`. -/
abbrev grid (m n : ℕ) : SimpleGraph (Fin m × Fin n) :=
  (pathGraph m).boxProd (pathGraph n)

/-- `T m n`: the number of vertices of a longest induced path in `P_m X P_n`. -/
noncomputable def T (m n : ℕ) : ℕ :=
  sSup {k : ℕ | ∃ S : Set (Fin m × Fin n), Nonempty ((grid m n).induce S ≃g pathGraph k)}

/-- A047408: the numbers congruent to 1, 4 or 6 mod 8; `A047408 j` is the `(j+1)`-st of them
(so `A047408 n` is the entry's a(n+1)). -/
noncomputable def A047408 (j : ℕ) : ℕ :=
  Nat.nth (fun x => x % 8 = 1 ∨ x % 8 = 4 ∨ x % 8 = 6) j

/-- Hasler's conjecture for the row m = 4: T(4,n) = A047408(n+1) - [n = 4] for all n >= 1. -/
theorem main : ∀ n : ℕ, 1 ≤ n → T 4 n = A047408 n - (if n = 4 then 1 else 0) := by
  sorry

end OMA.S_oeis_a360917
