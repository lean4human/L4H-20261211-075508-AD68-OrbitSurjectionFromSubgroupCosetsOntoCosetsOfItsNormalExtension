import Mathlib

-- The double coset HgH.
def ctpDoubleCoset {G : Type} [Group G] (H : Subgroup G) (g : G) : Set G :=
  {x | ∃ h ∈ H, ∃ k ∈ H, x = h * g * k}

-- Source: t_H(d) = |d| / |H| for d = HgH (number of left cosets of H in d).
noncomputable def ctpT {G : Type} [Group G] (H : Subgroup G) (g : G) : ℝ :=
  ((ctpDoubleCoset H g).ncard : ℝ) / (Nat.card H : ℝ)

-- Lemma (lem:orbit), with L = HN = H ⊔ N and d = HgH, φ(d) = LgL.
-- Surjectivity of xH ↦ xL: every left coset yL with y ∈ LgL equals xL for
-- some x ∈ HgH (yL = xL ↔ x⁻¹ * y ∈ L).  Consequently t_H(d) ≥ t_L(φ(d)).
def wishpool_target_prop : Prop :=
  ∀ (G : Type) [Group G] [Finite G] (H N : Subgroup G), N.Normal → ∀ g : G,
    (∀ y ∈ ctpDoubleCoset (H ⊔ N) g, ∃ x ∈ ctpDoubleCoset H g, x⁻¹ * y ∈ H ⊔ N) ∧
    ctpT (H ⊔ N) g ≤ ctpT H g
