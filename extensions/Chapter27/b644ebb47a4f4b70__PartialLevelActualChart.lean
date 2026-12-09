import CannasHarness.CodexAIGCChapter27PartialLevelNormalCoordinate
import CannasHarness.CodexAIGCChapter27PartialLevelKernelProduct
import Mathlib.Analysis.Normed.Module.FiniteDimension

set_option autoImplicit false
noncomputable section
open Set
open scoped ContDiff

namespace CannasHarness.Chapter27PartialLevelActualChart

variable {K N W : Type*}
    [NormedAddCommGroup K] [NormedSpace ℝ K] [CompleteSpace K] [FiniteDimensional ℝ K]
    [NormedAddCommGroup N] [NormedSpace ℝ N] [CompleteSpace N] [FiniteDimensional ℝ N]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

omit [FiniteDimensional ℝ W] in
theorem covector_factors_through_split_map {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : E →L[ℝ] W) (B : W →L[ℝ] E) (hB : Function.RightInverse B L)
    (d : E →L[ℝ] ℝ) (hd : ∀ x ∈ L.ker, d x = 0) :
    ∃ l : W →L[ℝ] ℝ, d = l.comp L := by
  refine ⟨d.comp B, ?_⟩
  ext x
  have hz : x - B (L x) ∈ L.ker := by
    change L (x - B (L x)) = 0
    rw [map_sub, hB, sub_self]
  have he := hd _ hz
  rw [map_sub] at he
  exact sub_eq_zero.mp he

omit [FiniteDimensional ℝ W] in
/-- The multiplier makes the actual corrected height critical at the
ambient point. This is a derivative statement, not a global regularity claim. -/
theorem corrected_height_has_zero_derivative {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → W) (h : E → ℝ) (x : E)
    (L : E →L[ℝ] W) (B : W →L[ℝ] E) (hB : Function.RightInverse B L)
    (d : E →L[ℝ] ℝ) (hf : HasFDerivAt f L x) (hh : HasFDerivAt h d x)
    (hc : ∀ v ∈ L.ker, d v = 0) :
    ∃ l : W →L[ℝ] ℝ, HasFDerivAt (fun y : E ↦ h y - l (f y)) (0 : E →L[ℝ] ℝ) x := by
  obtain ⟨l, he⟩ := covector_factors_through_split_map L B hB d hc
  refine ⟨l, ?_⟩
  have hr := hh.sub (l.hasFDerivAt.comp x hf)
  rw [← he, sub_self] at hr
  exact hr

/-- The real partial-level subtype is homeomorphic to an actual open subset
of the parameter--normal product. Surjectivity on the critical tangent
directions supplies the right inverse, and the normal coordinate is unchanged. -/
theorem actual_partialLevel_product_chart
    (f : K × N → W) (U : Set (K × N)) (ho : IsOpen U) (h0 : (0 : K × N) ∈ U)
    (hf : ContDiffOn ℝ ∞ f U) (L : K × N →L[ℝ] W) (hd : HasFDerivAt f L 0)
    (hsur : Function.Surjective (fun k : K ↦ L (k,0))) :
    ∃ V : Set (K × N),
      IsOpen V ∧ (0 : K × N) ∈ V ∧ V ⊆ U ∧
      ∃ T : Set ((L.toLinearMap.comp (LinearMap.inl ℝ K N)).ker × N),
        IsOpen T ∧ 0 ∈ T ∧
        ∃ h : {y : K × N // y ∈ V ∧ f y = f 0} ≃ₜ T,
          (∀ y, y.val = 0 → (h y).val = 0) ∧
          ∀ y, (h y).val.2 = y.val.2 := by
  let C : K →L[ℝ] W := L.comp ((ContinuousLinearMap.id ℝ K).prod (0 : K →L[ℝ] N))
  have hsC : Function.Surjective C := hsur
  obtain ⟨B, hBC⟩ := C.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hsC)
  have hB (z : W) : L (B z,0) = z :=
    congrArg (fun g : W →L[ℝ] W ↦ g z) hBC
  obtain ⟨e, he, hsub, he0, hl⟩ :=
    Chapter27PartialLevelNormalCoordinate.regularVector_linear_coordinate_preserving_normal
      f U ho 0 h0 hf L hd B hB
  let V := e.source
  let S := {y : K × N | y ∈ V ∧ f y = f 0}
  let J := L.toLinearMap.ker
  let A := (L.toLinearMap.comp (LinearMap.inl ℝ K N)).ker
  let H : Set J := Subtype.val ⁻¹' e.target
  have hH : IsOpen H := e.open_target.preimage continuous_subtype_val
  have hH0 : (0 : J) ∈ H := by
    change (0 : K × N) ∈ e.target
    rw [← he0]
    exact e.map_source he
  have hh (y : K × N) (hy : y ∈ V) : (e y ∈ J ↔ f y = f 0) := by
    change L (e y) = 0 ↔ f y = f 0
    rw [(hl y hy).1, sub_eq_zero]
  let F : S → H := fun y ↦ ⟨⟨e y.val, (hh y.val y.property.1).2 y.property.2⟩,
    e.map_source y.property.1⟩
  let G : H → S := fun x ↦ ⟨e.symm x.val.val, e.map_target x.property, by
    apply (hh _ (e.map_target x.property)).1
    rw [e.right_inv x.property]
    exact x.val.property⟩
  have heS : Continuous (fun y : S ↦ e y.val) :=
    (e.continuousOn.mono (fun _ hp ↦ hp.1 : S ⊆ e.source)).restrict
  have heH : Continuous (fun x : H ↦ e.symm x.val.val) :=
    e.continuousOn_symm.comp_continuous
      (continuous_subtype_val.comp continuous_subtype_val) (fun x ↦ x.property)
  let hJ : S ≃ₜ H := {
    toFun := F
    invFun := G
    left_inv := fun y ↦ Subtype.ext (e.left_inv y.property.1)
    right_inv := fun x ↦ Subtype.ext (Subtype.ext (e.right_inv x.property))
    continuous_toFun := (heS.subtype_mk _).subtype_mk _
    continuous_invFun := heH.subtype_mk _ }
  obtain ⟨q, hq⟩ := Chapter27PartialLevelKernelProduct.exists_partialLevelKernelProduct
    L.toLinearMap B.toLinearMap hB
  let qq : (A × N) ≃ₗ[ℝ] J := q
  let Q := qq.toContinuousLinearEquiv.toHomeomorph
  let T : Set (A × N) := Q ⁻¹' H
  have hT : IsOpen T := hH.preimage Q.continuous
  have hT0 : (0 : A × N) ∈ T := by
    change qq 0 ∈ H
    rw [map_zero]
    exact hH0
  let i : T ≃ₜ H := Q.subtype (fun _ ↦ Iff.rfl)
  refine ⟨V, e.open_source, he, hsub, T, hT, hT0, hJ.trans i.symm, ?_, ?_⟩
  · intro y hy
    have hyy : y = ⟨0, he, rfl⟩ := Subtype.ext hy
    subst y
    apply qq.injective
    change qq (qq.symm ⟨e 0, _⟩) = qq 0
    rw [LinearEquiv.apply_symm_apply, map_zero]
    exact Subtype.ext he0
  · intro y
    let z : J := ⟨e y.val, (hh y.val y.property.1).2 y.property.2⟩
    change (qq.symm z).2 = y.val.2
    calc
      _ = ((qq (qq.symm z)).val : K × N).2 := (hq (qq.symm z)).symm
      _ = z.val.2 := congrArg (fun u : J ↦ u.val.2) (qq.apply_symm_apply z)
      _ = y.val.2 := by simpa [z] using (hl y.val y.property.1).2

end CannasHarness.Chapter27PartialLevelActualChart
