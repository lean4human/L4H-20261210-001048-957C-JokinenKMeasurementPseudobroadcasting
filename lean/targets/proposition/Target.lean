import Mathlib

open scoped BigOperators ComplexOrder

/-- A finite measurement has positive semidefinite outcomes summing to the identity. -/
def JokinenPseudobroadcasting.IsPOVM {d : ℕ} {Ω : Type} [Fintype Ω]
    (M : Ω → Matrix (Fin d) (Fin d) ℂ) : Prop :=
  (∀ o, (M o).PosSemidef) ∧ ∑ o, M o = 1

/-- The preparations and effects of the subtheory in §VI. -/
def JokinenPseudobroadcasting.Subtheory {d : ℕ}
    (t a : Set (Matrix (Fin d) (Fin d) ℂ)) : Prop :=
  Convex ℝ t ∧ (∀ ρ ∈ t, ρ.PosSemidef ∧ ρ.trace = 1) ∧ Convex ℝ a ∧
    (∀ e ∈ a, e.PosSemidef ∧ (1 - e).PosSemidef) ∧
    1 ∈ a ∧ ∀ e ∈ a, 1 - e ∈ a

/-- Effects obtained from one finite measurement by binary classical post-processing. -/
def JokinenPseudobroadcasting.postprocessings {d m : ℕ}
    (p : Fin m → Matrix (Fin d) (Fin d) ℂ) : Set (Matrix (Fin d) (Fin d) ℂ) :=
  {e | ∃ c : Fin m → ℝ, (∀ o, 0 ≤ c o ∧ c o ≤ 1) ∧ e = ∑ o, (c o : ℂ) • p o}

/-- A family of generating measurements and classical mixing of the resulting effects. -/
def JokinenPseudobroadcasting.GeneratedBy {d : ℕ}
    (a : Set (Matrix (Fin d) (Fin d) ℂ)) (k : ℕ) : Prop :=
  ∃ (m : Fin k → ℕ) (p : ∀ j, Fin (m j) → Matrix (Fin d) (Fin d) ℂ),
    (∀ j, JokinenPseudobroadcasting.IsPOVM (p j)) ∧
      a = convexHull ℝ (⋃ j, JokinenPseudobroadcasting.postprocessings (p j))

noncomputable def JokinenPseudobroadcasting.partialTraceRight {A B : Type*} [Fintype B]
    (joint : Matrix (A × B) (A × B) ℂ) : Matrix A A ℂ :=
  fun a c => ∑ b, joint (a, b) (c, b)

/-- Trace out all factors except the factor indexed by i. -/
noncomputable def JokinenPseudobroadcasting.partialTraceKeep {d n : ℕ} (i : Fin n)
    (x : Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ :=
  JokinenPseudobroadcasting.partialTraceRight (x.submatrix
    (fun z : Fin d × ({j : Fin n // j ≠ i} → Fin d) =>
      fun j => if h : j = i then z.1 else z.2 ⟨j, h⟩)
    (fun z : Fin d × ({j : Fin n // j ≠ i} → Fin d) =>
      fun j => if h : j = i then z.1 else z.2 ⟨j, h⟩))

noncomputable def JokinenPseudobroadcasting.tensorEffects {d n : ℕ}
    (e : Fin n → Matrix (Fin d) (Fin d) ℂ) :
    Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ :=
  fun y x => ∏ i, e i (y i) (x i)

/-- The trace, one-factor marginal, and product-effect conditions of (6) and (7). -/
def JokinenPseudobroadcasting.PseudoBroadcastable {d : ℕ}
    (t a : Set (Matrix (Fin d) (Fin d) ℂ)) (n : ℕ) : Prop :=
  ∃ ξ : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ]
      Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ,
    (∀ x, (ξ x).trace = x.trace) ∧
    (∀ i, ∀ ρ ∈ t, ∀ e ∈ a,
      (e * JokinenPseudobroadcasting.partialTraceKeep i (ξ ρ)).trace = (e * ρ).trace) ∧
    ∀ ρ ∈ t, ∀ e : Fin n → Matrix (Fin d) (Fin d) ℂ,
      (∀ i, e i ∈ a) → 0 ≤ (ξ ρ * JokinenPseudobroadcasting.tensorEffects e).trace

/-- Preparation and measurement non-contextuality as in (5). -/
def JokinenPseudobroadcasting.Noncontextual {d : ℕ}
    (t a : Set (Matrix (Fin d) (Fin d) ℂ)) : Prop :=
  ∃ (ι : Type) (g s : ι → Matrix (Fin d) (Fin d) ℂ),
    (∀ l, ∀ ρ ∈ t, 0 ≤ (ρ * g l).trace) ∧
    (∀ ρ ∈ t, HasSum (fun l => (ρ * g l).trace) 1) ∧
    (∀ l, ∀ e ∈ a, 0 ≤ (s l * e).trace) ∧ (∀ l, (s l).trace = 1) ∧
    ∀ ρ ∈ t, ∀ e ∈ a,
      HasSum (fun l => (ρ * g l).trace * (s l * e).trace) (ρ * e).trace

/-- The generator-count conjecture in the last paragraph of Appendix D. -/
def wishpool_target_prop : Prop :=
  ∀ (d k : ℕ) (t a : Set (Matrix (Fin d) (Fin d) ℂ)),
    JokinenPseudobroadcasting.Subtheory t a → JokinenPseudobroadcasting.GeneratedBy a k →
      (JokinenPseudobroadcasting.PseudoBroadcastable t a k ↔
        JokinenPseudobroadcasting.Noncontextual t a)
