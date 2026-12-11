import Target

private def cosetsIn {G : Type} [Group G] (K : Subgroup G) (g : G) : Set (G ⧸ K) :=
  QuotientGroup.mk '' ctpDoubleCoset K g

private theorem cosetCount {G : Type} [Group G] [Finite G] (K : Subgroup G) (g : G) :
    ctpT K g = (cosetsIn K g).ncard := by
  have hs : QuotientGroup.mk ⁻¹' cosetsIn K g = ctpDoubleCoset K g := by
    ext v
    constructor
    · rintro ⟨x, ⟨a, ha, b, hb, rfl⟩, hx⟩
      have h := QuotientGroup.eq.mp hx
      refine ⟨a, ha, b * ((a * g * b)⁻¹ * v), K.mul_mem hb h, ?_⟩
      simp [← mul_assoc]
    · intro hv
      exact ⟨v, hv, rfl⟩
  have hc := Nat.card_congr (QuotientGroup.preimageMkEquivSubgroupProdSet K (cosetsIn K g))
  rw [hs, Nat.card_prod, Nat.card_coe_set_eq, Nat.card_coe_set_eq] at hc
  have hk : (Nat.card K : ℝ) ≠ 0 := by exact_mod_cast (Nat.card_pos (α := K)).ne'
  unfold ctpT
  rw [hc, Nat.cast_mul, mul_div_cancel_left₀ _ hk]

/-- The surjection of cosets in Ma and Zhang's orbit lemma. -/
theorem wishpool_solution : wishpool_target_prop := by
  intro G _ _ H N hN g
  let normal : N.Normal := hN
  let L := H ⊔ N
  have hHL : H ≤ L := le_sup_left
  have hNL : N ≤ L := le_sup_right
  have liftCoset : ∀ y ∈ ctpDoubleCoset L g, ∃ x ∈ ctpDoubleCoset H g, x⁻¹ * y ∈ L := by
    rintro y ⟨a, ha, b, hb, rfl⟩
    obtain ⟨h, hh, n, hn, rfl⟩ := Subgroup.mem_sup_of_normal_right.mp ha
    refine ⟨h * g, ⟨h, hh, 1, H.one_mem, by simp⟩, ?_⟩
    have heq : (h * g)⁻¹ * (h * n * g * b) = (g⁻¹ * n * g) * b := by group
    rw [heq]
    exact L.mul_mem (hNL (hN.conj_mem' n hn g)) hb
  refine ⟨liftCoset, ?_⟩
  let mapCoset : cosetsIn H g → cosetsIn L g := fun q =>
    ⟨Subgroup.quotientMapOfLE hHL q.val, by
      obtain ⟨x, hx, hxq⟩ := q.property
      refine ⟨x, ?_, ?_⟩
      · obtain ⟨a, ha, b, hb, rfl⟩ := hx
        exact ⟨a, hHL ha, b, hHL hb, rfl⟩
      · rw [← hxq, Subgroup.quotientMapOfLE_apply_mk]⟩
  have mapSurjective : Function.Surjective mapCoset := by
    intro q
    obtain ⟨y, hy, hyq⟩ := q.property
    obtain ⟨x, hx, hxy⟩ := liftCoset y hy
    refine ⟨⟨QuotientGroup.mk x, ⟨x, hx, rfl⟩⟩, ?_⟩
    apply Subtype.ext
    exact (QuotientGroup.eq.mpr hxy).trans hyq
  have hcard := Nat.card_le_card_of_surjective mapCoset mapSurjective
  change ctpT L g ≤ ctpT H g
  rw [cosetCount, cosetCount]
  exact_mod_cast hcard
