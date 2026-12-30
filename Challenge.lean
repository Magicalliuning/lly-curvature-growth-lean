module

public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Card

public section

namespace LLYCurvatureGrowth

/-- **Equation (2.1) (`arXiv:2612.33406`)**: From the optimal-transport definition of nonnegative
Lin--Lu--Yau curvature for lazy simple random walk (`κ_LLY(x, y) ≥ 0`), any `1`-Lipschitz function
`h : V → ℝ` with `h y - h x = 1` along an edge `x ~ y` satisfies `L h y ≤ L h x`. -/
theorem lly_laplacian_comparison {V : Type} (G : SimpleGraph V)
    [∀ v : V, Fintype (G.neighborSet v)]
    (hconn : G.Connected)
    (hcurv : ∀ (x y : V), G.Adj x y →
      ∀ δ : ℝ, 0 < δ → ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
        ∃ π : Option (G.neighborSet x) → Option (G.neighborSet y) → ℝ,
          (∀ a b, 0 ≤ π a b) ∧
          (∀ a, (∑ b : Option (G.neighborSet y), π a b) =
            match a with
            | none => 1 - ε
            | some _ => ε / (Fintype.card (G.neighborSet x) : ℝ)) ∧
          (∀ b, (∑ a : Option (G.neighborSet x), π a b) =
            match b with
            | none => 1 - ε
            | some _ => ε / (Fintype.card (G.neighborSet y) : ℝ)) ∧
          (∑ a : Option (G.neighborSet x), ∑ b : Option (G.neighborSet y),
            π a b * (G.dist (Option.elim a x Subtype.val) (Option.elim b y Subtype.val) : ℝ)) ≤
          1 + δ * ε)
    {x y : V} (hxy : G.Adj x y)
    (h : V → ℝ) (hlip : ∀ u v : V, G.Adj u v → |h u - h v| ≤ 1)
    (hstep : h y - h x = 1) :
    (∑ w : G.neighborSet y, (h w.1 - h y)) / (Fintype.card (G.neighborSet y) : ℝ) ≤
    (∑ z : G.neighborSet x, (h z.1 - h x)) / (Fintype.card (G.neighborSet x) : ℝ) := by
  sorry

/-- **Equation (3.1) (`arXiv:2612.33406`)**: Preliminary uniform polynomial sphere and ball bounds
`|S(o, t)| ≤ C(t + 2d, 2d)` and `|B(o, r)| ≤ C(r + 2d + 1, 2d + 1)` for every connected graph
(finite or infinite) of maximum degree at most `d ≥ 2` with nonnegative Lin--Lu--Yau curvature. -/
theorem lly_rough_sphere_and_ball_bounds (d : ℕ) (hd : 2 ≤ d)
    {V : Type} (G : SimpleGraph V)
    [∀ v : V, Fintype (G.neighborSet v)]
    (hconn : G.Connected)
    (hdeg : ∀ v : V, Fintype.card (G.neighborSet v) ≤ d)
    (hcurv : ∀ (x y : V), G.Adj x y →
      ∀ δ : ℝ, 0 < δ → ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
        ∃ π : Option (G.neighborSet x) → Option (G.neighborSet y) → ℝ,
          (∀ a b, 0 ≤ π a b) ∧
          (∀ a, (∑ b : Option (G.neighborSet y), π a b) =
            match a with
            | none => 1 - ε
            | some _ => ε / (Fintype.card (G.neighborSet x) : ℝ)) ∧
          (∀ b, (∑ a : Option (G.neighborSet x), π a b) =
            match b with
            | none => 1 - ε
            | some _ => ε / (Fintype.card (G.neighborSet y) : ℝ)) ∧
          (∑ a : Option (G.neighborSet x), ∑ b : Option (G.neighborSet y),
            π a b * (G.dist (Option.elim a x Subtype.val) (Option.elim b y Subtype.val) : ℝ)) ≤
          1 + δ * ε)
    (o : V) :
    (∀ t : ℕ, Set.Finite {x : V | G.dist o x = t} ∧
      Set.ncard {x : V | G.dist o x = t} ≤ (t + 2 * d).choose (2 * d)) ∧
    (∀ r : ℕ, Set.Finite {x : V | G.dist o x ≤ r} ∧
      Set.ncard {x : V | G.dist o x ≤ r} ≤ (r + 2 * d + 1).choose (2 * d + 1)) := by
  sorry

/-- **Appendix A (`arXiv:2612.33406`)**: Direct explicit ball volume bound
`|B(o, r)| ≤ 2 M_d (1 + k C(r + k, k))` whenever `r_d ≥ 1` satisfies
`((r_d + 2d + 1).choose (2d + 1) : ℝ) < (1 + 1 / d)^r_d`. -/
theorem lly_explicit_direct_ball_bound (d : ℕ) (hd : 2 ≤ d)
    (r_d : ℕ) (hrd1 : 1 ≤ r_d)
    (hrd : (((r_d + 2 * d + 1).choose (2 * d + 1) : ℕ) : ℝ) < (1 + 1 / (d : ℝ)) ^ r_d)
    {V : Type} (G : SimpleGraph V)
    [∀ v : V, Fintype (G.neighborSet v)]
    (hconn : G.Connected)
    (hdeg : ∀ v : V, Fintype.card (G.neighborSet v) ≤ d)
    (hcurv : ∀ (x y : V), G.Adj x y →
      ∀ δ : ℝ, 0 < δ → ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
        ∃ π : Option (G.neighborSet x) → Option (G.neighborSet y) → ℝ,
          (∀ a b, 0 ≤ π a b) ∧
          (∀ a, (∑ b : Option (G.neighborSet y), π a b) =
            match a with
            | none => 1 - ε
            | some _ => ε / (Fintype.card (G.neighborSet x) : ℝ)) ∧
          (∀ b, (∑ a : Option (G.neighborSet x), π a b) =
            match b with
            | none => 1 - ε
            | some _ => ε / (Fintype.card (G.neighborSet y) : ℝ)) ∧
          (∑ a : Option (G.neighborSet x), ∑ b : Option (G.neighborSet y),
            π a b * (G.dist (Option.elim a x Subtype.val) (Option.elim b y Subtype.val) : ℝ)) ≤
          1 + δ * ε)
    (o : V) (r : ℕ) (hr : 1 ≤ r) :
    Set.Finite {x : V | G.dist o x ≤ r} ∧
    Set.ncard {x : V | G.dist o x ≤ r} ≤
      2 * (r_d + 2 * d + 1).choose (2 * d + 1) * (1 + (d / 2) * (r + d / 2).choose (d / 2)) := by
  sorry

/-- **Theorem 1.1 (`arXiv:2612.33406`, sharp sphere and ball upper bounds)**: For every `d ≥ 2`,
setting `k = d / 2`, there exists a constant `C_d > 0` depending only on `d` such that for every
connected simple unweighted graph `G` (finite or infinite) of maximum degree at most `d` with
nonnegative Lin--Lu--Yau curvature, every center `o`, every integer `t ≥ 0`, and every real `R ≥ 1`:
`|S(o, t)| ≤ C_d (1 + t)^(k - 1)` and `|B(o, R)| ≤ C_d R^k`. -/
theorem lly_sharp_sphere_and_ball_bounds (d : ℕ) (hd : 2 ≤ d) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {V : Type} (G : SimpleGraph V) [∀ v : V, Fintype (G.neighborSet v)],
        G.Connected →
        (∀ v : V, Fintype.card (G.neighborSet v) ≤ d) →
        (∀ (x y : V), G.Adj x y →
          ∀ δ : ℝ, 0 < δ → ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
            ∃ π : Option (G.neighborSet x) → Option (G.neighborSet y) → ℝ,
              (∀ a b, 0 ≤ π a b) ∧
              (∀ a, (∑ b : Option (G.neighborSet y), π a b) =
                match a with
                | none => 1 - ε
                | some _ => ε / (Fintype.card (G.neighborSet x) : ℝ)) ∧
              (∀ b, (∑ a : Option (G.neighborSet x), π a b) =
                match b with
                | none => 1 - ε
                | some _ => ε / (Fintype.card (G.neighborSet y) : ℝ)) ∧
              (∑ a : Option (G.neighborSet x), ∑ b : Option (G.neighborSet y),
                π a b * (G.dist (Option.elim a x Subtype.val) (Option.elim b y Subtype.val) : ℝ)) ≤
              1 + δ * ε) →
        ∀ o : V,
          (∀ t : ℕ, Set.Finite {x : V | G.dist o x = t} ∧
            ((Set.ncard {x : V | G.dist o x = t} : ℕ) : ℝ) ≤
              C * ((1 + t : ℕ) : ℝ) ^ (d / 2 - 1)) ∧
          (∀ R : ℝ, 1 ≤ R → Set.Finite {x : V | (G.dist o x : ℝ) ≤ R} ∧
            ((Set.ncard {x : V | (G.dist o x : ℝ) ≤ R} : ℕ) : ℝ) ≤
              C * R ^ (d / 2)) := by
  sorry

/-- **Theorem 1.1 (`arXiv:2612.33406`, sharpness for all `d ≥ 2`)**: For every `d ≥ 2`, setting
`k = d / 2`, there exists a connected `d`-regular bipartite graph with nonnegative Lin--Lu--Yau
curvature (`ℤ^k` when `d` is even, `ℤ^k □ K_2` when `d` is odd) and a center `o` attaining the
growth lower bounds `C(t + k - 1, k - 1) ≤ |S(o, t)|` and `C(t + k, k) ≤ |B(o, t)|` for all
`t ≥ 0`. -/
theorem lly_sharpness_even_and_odd (d : ℕ) (hd : 2 ≤ d) :
    ∃ (V : Type) (G : SimpleGraph V) (_ : ∀ v : V, Fintype (G.neighborSet v)),
      G.Connected ∧
      (∀ v : V, Fintype.card (G.neighborSet v) = d) ∧
      (∃ col : V → Bool, ∀ x y : V, G.Adj x y → col x ≠ col y) ∧
      (∀ (x y : V), G.Adj x y →
        ∀ δ : ℝ, 0 < δ → ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
          ∃ π : Option (G.neighborSet x) → Option (G.neighborSet y) → ℝ,
            (∀ a b, 0 ≤ π a b) ∧
            (∀ a, (∑ b : Option (G.neighborSet y), π a b) =
              match a with
              | none => 1 - ε
              | some _ => ε / (Fintype.card (G.neighborSet x) : ℝ)) ∧
            (∀ b, (∑ a : Option (G.neighborSet x), π a b) =
              match b with
              | none => 1 - ε
              | some _ => ε / (Fintype.card (G.neighborSet y) : ℝ)) ∧
            (∑ a : Option (G.neighborSet x), ∑ b : Option (G.neighborSet y),
              π a b * (G.dist (Option.elim a x Subtype.val) (Option.elim b y Subtype.val) : ℝ)) ≤
            1 + δ * ε) ∧
      ∃ o : V, ∀ t : ℕ,
        Set.Finite {x : V | G.dist o x = t} ∧
        Set.Finite {x : V | G.dist o x ≤ t} ∧
        (t + d / 2 - 1).choose (d / 2 - 1) ≤ Set.ncard {x : V | G.dist o x = t} ∧
        (t + d / 2).choose (d / 2) ≤ Set.ncard {x : V | G.dist o x ≤ t} := by
  sorry

end LLYCurvatureGrowth
