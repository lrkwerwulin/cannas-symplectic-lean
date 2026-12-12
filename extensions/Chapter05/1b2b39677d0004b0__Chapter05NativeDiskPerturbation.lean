import CannasHarness.Chapter05NativeCompactPointIsotopy

/-! Extension by the identity across a genuine open topological disk.
Using a single compact carrier for all times gives continuity of both
the ambient family and its inverses, including across the frontier. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace CannasHarness.Ch05NativeDiskPerturbation
open Set
open Ch05NativeCompactPointIsotopy

private def extendAt {X : Type*} {U : Set X} (G : ℝ → U → U) (t : ℝ) (x : X) : X := by
  classical
  exact if hx : x ∈ U then (G t ⟨x, hx⟩).1 else x

private theorem extendAt_of_notMem {X : Type*} {U : Set X} (G : ℝ → U → U)
    (t : ℝ) {x : X} (hx : x ∉ U) : extendAt G t x = x := by
  classical
  simp [extendAt, hx]

private theorem extendAt_eq_of_outside_compact {X : Type*} {U : Set X} {G : ℝ → U → U}
    {K : Set U} (hfix : ∀ t z, z ∉ K → G t z = z) (t : ℝ) {x : X}
    (hx : x ∉ (Subtype.val : U → X) '' K) :
    extendAt G t x = x := by
  classical
  by_cases hu : x ∈ U
  · rw [extendAt, dif_pos hu, hfix t _ (fun hK => hx ⟨⟨x, hu⟩, hK, rfl⟩)]
  · exact extendAt_of_notMem G t hu

private theorem continuous_extendAt {X : Type*} [TopologicalSpace X] [T2Space X]
    {U : Set X} (hU : IsOpen U) {G : ℝ → U → U}
    (hG : Continuous (fun v : ℝ × U => G v.1 v.2))
    {K : Set U} (hK : IsCompact K) (hfix : ∀ t z, z ∉ K → G t z = z) :
    Continuous (fun v : ℝ × X => extendAt G v.1 v.2) := by
  classical
  let KU := (Subtype.val : U → X) '' K
  have hKU : IsClosed KU := (hK.image continuous_subtype_val).isClosed
  let A : Set (ℝ × X) := Prod.snd ⁻¹' U
  let B : Set (ℝ × X) := Prod.snd ⁻¹' KUᶜ
  let f : ℝ × X → X := fun v => extendAt G v.1 v.2
  have hA : ContinuousOn f A := by
    rw [continuousOn_iff_continuous_restrict]
    let d : A → ℝ × U := fun v => (v.1.1, ⟨v.1.2, v.2⟩)
    have hd : Continuous d := (continuous_fst.comp continuous_subtype_val).prodMk
      ((continuous_snd.comp continuous_subtype_val).subtype_mk _)
    have heq : A.restrict f = fun v => (G (d v).1 (d v).2).1 := by
      funext z
      exact dif_pos z.2
    rw [heq]
    exact continuous_subtype_val.comp (hG.comp hd)
  have hB : ContinuousOn f B := continuous_snd.continuousOn.congr
    (fun v hv => extendAt_eq_of_outside_compact hfix v.1 hv)
  have hAB : A ∪ B = univ := eq_univ_of_forall fun v => by
    by_cases h : v.2 ∈ U
    · exact Or.inl h
    · exact Or.inr (fun hv => h (by obtain ⟨y, _, hy⟩ := hv; exact hy ▸ y.2))
  exact continuousOn_univ.mp (hAB ▸ hA.union_of_isOpen hB
    (hU.preimage continuous_snd) (hKU.isOpen_compl.preimage continuous_snd))

private def extendHomeomorph {X : Type*} [TopologicalSpace X] [T2Space X]
    {U : Set X} (hU : IsOpen U) (G : ℝ → U ≃ₜ U)
    (hG : Continuous (fun v : ℝ × U => G v.1 v.2))
    (hGi : Continuous (fun v : ℝ × U => (G v.1).symm v.2))
    {K : Set U} (hK : IsCompact K) (hfix : ∀ t z, z ∉ K → G t z = z)
    (t : ℝ) : X ≃ₜ X where
  toFun := extendAt (fun s => G s) t
  invFun := extendAt (fun s => (G s).symm) t
  left_inv x := by
    classical
    by_cases hx : x ∈ U
    · simp only [extendAt, dif_pos hx]
      rw [dif_pos ((G t) ⟨x, hx⟩).2]
      exact congrArg Subtype.val ((G t).symm_apply_apply ⟨x, hx⟩)
    · simp only [extendAt, dif_neg hx]
  right_inv x := by
    classical
    by_cases hx : x ∈ U
    · simp only [extendAt, dif_pos hx]
      rw [dif_pos ((G t).symm ⟨x, hx⟩).2]
      exact congrArg Subtype.val ((G t).apply_symm_apply ⟨x, hx⟩)
    · simp only [extendAt, dif_neg hx]
  continuous_toFun := (continuous_extendAt hU hG hK hfix).comp (continuous_const.prodMk continuous_id)
  continuous_invFun :=
    (continuous_extendAt hU (G := fun s => ((G s).symm : U → U)) hGi hK (fun s z hz => (G s).injective
      (by rw [(G s).apply_symm_apply, hfix s z hz]))).comp (continuous_const.prodMk continuous_id)

/-- Move between any two points of the same genuine open disk by
an ambient isotopy whose support is contained in one compact subset
of that disk. No boundary parametrization is assumed. -/
theorem open_disk_compact_point_isotopy {X : Type*} [TopologicalSpace X] [T2Space X]
    {U : Set X} (hU : IsOpen U) (D : U ≃ₜ (ℝ × ℝ)) (p q : U) :
    ∃ (K : Set X) (G : ℝ → X ≃ₜ X), IsCompact K ∧ K ⊆ U ∧
      (Continuous (fun v : ℝ × X => G v.1 v.2)) ∧
      (Continuous (fun v : ℝ × X => (G v.1).symm v.2)) ∧
      (∀ z, G 0 z = z) ∧ G 1 p.1 = q.1 ∧ (∀ t z, z ∉ K → G t z = z) := by
  classical
  obtain ⟨A, H, hA, hH, hHi, h0, h1, hHfix⟩ := realPlane_compact_point_isotopy (D p) (D q)
  let K : Set U := D.symm '' A
  let G : ℝ → U ≃ₜ U := fun t => (D.trans (H t)).trans D.symm
  have hK : IsCompact K := hA.image D.symm.continuous
  have hG : Continuous (fun v : ℝ × U => G v.1 v.2) :=
    D.symm.continuous.comp (hH.comp (continuous_fst.prodMk (D.continuous.comp continuous_snd)))
  have hGi : Continuous (fun v : ℝ × U => (G v.1).symm v.2) :=
    D.symm.continuous.comp (hHi.comp (continuous_fst.prodMk (D.continuous.comp continuous_snd)))
  have hGfix : ∀ t z, z ∉ K → G t z = z := by
    intro t z hz
    change D.symm (H t (D z)) = z
    rw [hHfix t _ (fun a => hz ⟨D z, a, D.symm_apply_apply z⟩), D.symm_apply_apply]
  let P := extendHomeomorph hU G hG hGi hK hGfix
  refine ⟨Subtype.val '' K, P, hK.image continuous_subtype_val,
    (by rintro _ ⟨x, _, rfl⟩; exact x.2),
    continuous_extendAt hU hG hK hGfix,
    continuous_extendAt hU (G := fun s => ((G s).symm : U → U)) hGi hK (fun s z hz => (G s).injective
      (by rw [(G s).apply_symm_apply, hGfix s z hz])), ?_, ?_,
    fun t z hz => extendAt_eq_of_outside_compact hGfix t hz⟩
  · intro z
    change extendAt (fun t => G t) 0 z = z
    by_cases hz : z ∈ U
    · rw [extendAt, dif_pos hz]
      change (D.symm (H 0 (D ⟨z, hz⟩))).1 = z
      rw [h0, D.symm_apply_apply]
    · exact extendAt_of_notMem (fun t => G t) 0 hz
  · change extendAt (fun t => G t) 1 p.1 = q.1
    rw [extendAt, dif_pos p.2]
    change (D.symm (H 1 (D p))).1 = q.1
    rw [h1, D.symm_apply_apply]

/-- A homeomorphism supported in a free set does not create or move any
fixed point under postcomposition with the original dynamics. -/
theorem postcompose_supported_free_fix_iff {X : Type*} [TopologicalSpace X]
    (F G : X ≃ₜ X) {U : Set X} (hfree : Disjoint (F '' U) U)
    (hG : ∀ x, x ∉ U → G x = x) (x : X) :
    G (F x) = x ↔ F x = x := by
  by_cases hx : F x ∈ U
  · have hg : G (F x) ∈ U := by
      by_contra hn
      exact hn ((G.injective (hG (G (F x)) hn)).symm ▸ hx)
    constructor
    · intro h
      exact False.elim (Set.disjoint_left.mp hfree ⟨x, h ▸ hg, rfl⟩ hx)
    · intro h
      exact False.elim (Set.disjoint_left.mp hfree ⟨x, h ▸ hx, rfl⟩ hx)
  · rw [hG _ hx]

#print axioms open_disk_compact_point_isotopy
#print axioms postcompose_supported_free_fix_iff
end CannasHarness.Ch05NativeDiskPerturbation
