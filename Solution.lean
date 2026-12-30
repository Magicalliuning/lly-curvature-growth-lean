module

public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Card
import LLYCurvatureGrowth

public section

namespace LLYCurvatureGrowth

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
    (∑ z : G.neighborSet x, (h z.1 - h x)) / (Fintype.card (G.neighborSet x) : ℝ) :=
  lly_laplacian_comparison_proof G hconn hcurv hxy h hlip hstep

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
      Set.ncard {x : V | G.dist o x ≤ r} ≤ (r + 2 * d + 1).choose (2 * d + 1)) :=
  lly_rough_sphere_and_ball_bounds_proof d hd G hconn hdeg hcurv o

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
      2 * (r_d + 2 * d + 1).choose (2 * d + 1) * (1 + (d / 2) * (r + d / 2).choose (d / 2)) :=
  lly_explicit_direct_ball_bound_proof d hd r_d hrd1 hrd G hconn hdeg hcurv o r hr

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
              C * R ^ (d / 2)) :=
  lly_sharp_sphere_and_ball_bounds_proof d hd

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
        (t + d / 2).choose (d / 2) ≤ Set.ncard {x : V | G.dist o x ≤ t} :=
  lly_sharpness_even_and_odd_proof d hd

end LLYCurvatureGrowth
