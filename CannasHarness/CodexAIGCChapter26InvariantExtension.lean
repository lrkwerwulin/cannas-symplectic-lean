import CannasHarness.CodexAIGCUnnumbered26CE
import CannasHarness.CodexAIGCUnnumbered25SmoothCurvature

/-! §26.2 PDF173:b006–007: evaluation at the identity and its inverse on
actual left-invariant differential tensors, in every degree. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch26InvariantExtension

variable {D G : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [Group G] [TopologicalSpace G] [ChartedSpace D G] [LieGroup 𝓘(ℝ,D) ∞ G]
local notation "ID" => 𝓘(ℝ,D)
local notation "𝓛" => fun (g : G) (h : G) => g * h

omit [FiniteDimensional ℝ D] in
private theorem smoothL (g : G) : ContMDiff ID ID ∞ (𝓛 g) :=
  contMDiff_const.mul contMDiff_id

/-- Extend a genuine continuous alternating cochain by the derivative of
left translation by the inverse group element. -/
def extendLeftInvariant {k : ℕ} (a : Ch26ChevalleyCochain D k) : Form D G k :=
  fun p => a.compContinuousLinearMap (mfderiv ID ID (𝓛 p⁻¹) p)

omit [FiniteDimensional ℝ D] [LieGroup 𝓘(ℝ,D) ∞ G] in
@[simp] theorem extendLeftInvariant_atUnit {k : ℕ} (a : Ch26ChevalleyCochain D k) :
    extendLeftInvariant (G := G) a (1 : G) = a := by
  have he : (fun h : G => (1 : G) * h) = id := funext one_mul
  unfold extendLeftInvariant
  rw [inv_one]
  change a.compContinuousLinearMap (mfderiv ID ID (fun h : G => (1 : G) * h) 1) = a
  rw [he,mfderiv_id]
  rfl

omit [FiniteDimensional ℝ D] in
private theorem mfderiv_left_mul_inverse (g p : G) :
    (show D →L[ℝ] D from mfderiv ID ID (𝓛 (g*p)⁻¹) (g*p)).comp
      (mfderiv ID ID (𝓛 g) p) = mfderiv ID ID (𝓛 p⁻¹) p := by
  have h := mfderiv_comp p
    ((smoothL (D := D) (g*p)⁻¹).mdifferentiableAt (x := g*p) (by simp))
    ((smoothL (D := D) g).mdifferentiableAt (by simp))
  have he : (𝓛 (g*p)⁻¹) ∘ (𝓛 g) = (𝓛 p⁻¹) := by
    funext h
    change (g*p)⁻¹ * (g*h) = p⁻¹*h
    simp [mul_assoc]
  rw [he] at h
  exact h.symm

omit [FiniteDimensional ℝ D] in
theorem extendLeftInvariant_invariant {k : ℕ} (a : Ch26ChevalleyCochain D k) :
    Form.LeftInvariant (extendLeftInvariant (G := G) a) := by
  intro g
  funext p
  apply ContinuousAlternatingMap.ext
  intro v
  change a (fun i => mfderiv ID ID (𝓛 (g*p)⁻¹) (g*p) (mfderiv ID ID (𝓛 g) p (v i))) =
    a (fun i => mfderiv ID ID (𝓛 p⁻¹) p (v i))
  apply congrArg a
  funext i
  exact DFunLike.congr_fun (mfderiv_left_mul_inverse (D := D) g p) (v i)

omit [FiniteDimensional ℝ D] [LieGroup 𝓘(ℝ,D) ∞ G] in
theorem extendLeftInvariant_eq_of_invariant {k : ℕ} (α : Form D G k)
    (hα : Form.LeftInvariant α) : extendLeftInvariant (D := D) (α (1 : G)) = α := by
  funext p
  have h := congrFun (hα p⁻¹) p
  let L : D →L[ℝ] D := mfderiv ID ID (𝓛 p⁻¹) p
  change (α (p⁻¹*p)).compContinuousLinearMap L = α p at h
  rw [inv_mul_cancel] at h
  exact h

/-- Every genuine invariant tensor is uniquely determined by its value at
the identity. The inverse uses the actual group derivative, not an abstract
extension assumption. -/
def invariantFormEquivCochain (k : ℕ) :
    {α : Form D G k // Form.LeftInvariant α} ≃ Ch26ChevalleyCochain D k where
  toFun α := α.1 1
  invFun a := ⟨extendLeftInvariant a,extendLeftInvariant_invariant a⟩
  left_inv α := Subtype.ext (extendLeftInvariant_eq_of_invariant α.1 α.2)
  right_inv := extendLeftInvariant_atUnit

#print axioms extendLeftInvariant_atUnit
#print axioms extendLeftInvariant_invariant
#print axioms extendLeftInvariant_eq_of_invariant
#print axioms invariantFormEquivCochain

section Alt
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private def altCLM (k : ℕ) :
    ContinuousMultilinearMap ℝ (fun _ : Fin k => E) ℝ →L[ℝ] E [⋀^Fin k]→L[ℝ] ℝ :=
  ({ toFun := ContinuousMultilinearMap.alternatization
     map_add' := map_add _
     map_smul' := by
       intro r f
       apply ContinuousAlternatingMap.ext
       intro v
       change ContinuousMultilinearMap.alternatization (r • f) v =
         r • ContinuousMultilinearMap.alternatization f v
       simp only [ContinuousMultilinearMap.alternatization_apply_apply,
        ContinuousMultilinearMap.smul_apply, Finset.smul_sum]
       apply Finset.sum_congr rfl
       intro sigma _
       exact smul_comm (Equiv.Perm.sign sigma) r (f (v ∘ sigma)) } :
      ContinuousMultilinearMap ℝ (fun _ : Fin k => E) ℝ →ₗ[ℝ] E [⋀^Fin k]→L[ℝ] ℝ).mkContinuous
    k.factorial (by
      intro f
      change ‖ContinuousMultilinearMap.alternatization f‖ ≤ (k.factorial : ℝ) * ‖f‖
      rw [← ContinuousAlternatingMap.norm_toContinuousMultilinearMap,
        ContinuousMultilinearMap.alternatization_apply_toContinuousMultilinearMap]
      refine (norm_sum_le _ _).trans_eq ?_
      simp [norm_units_zsmul, ContinuousMultilinearMap.norm_domDomCongr, Fintype.card_perm])

private theorem altCLM_of_alt {k : ℕ} (a : E [⋀^Fin k]→L[ℝ] ℝ) :
    altCLM k a.toContinuousMultilinearMap = (k.factorial : ℝ) • a := by
  apply ContinuousAlternatingMap.toAlternatingMap_injective
  change (ContinuousMultilinearMap.alternatization a.toContinuousMultilinearMap).toAlternatingMap =
    ((k.factorial : ℝ) • a).toAlternatingMap
  rw [ContinuousMultilinearMap.alternatization_apply_toAlternatingMap]
  have h := AlternatingMap.coe_alternatization a.toAlternatingMap
  change MultilinearMap.alternatization a.toContinuousMultilinearMap.toMultilinearMap = _ at h
  rw [h]
  ext v
  change (Fintype.card (Fin k)).factorial • a v = (k.factorial : ℝ) • a v
  simp [nsmul_eq_mul]

/-- Smooth precomposition by a varying linear map for actual continuous
alternating forms of every degree (including degree zero). -/
theorem contDiff_precompose_constant_alt {k : ℕ} (a : E [⋀^Fin k]→L[ℝ] ℝ) :
    ContDiff ℝ ∞ (fun H : E →L[ℝ] E => a.compContinuousLinearMap H) := by
  let ARG (H : E →L[ℝ] E) := ((fun _ : Fin k => H),a.toContinuousMultilinearMap)
  have hARG : ContDiff ℝ ∞ ARG :=
    (contDiff_pi.mpr fun _ => contDiff_id).prodMk contDiff_const
  let K (xy : (Fin k → E →L[ℝ] E) × ContinuousMultilinearMap ℝ (fun _ : Fin k => E) ℝ) :=
    xy.2.compContinuousLinearMap xy.1
  have hK : ContDiff ℝ ∞ K := contDiff_iff_contDiffAt.mpr fun x =>
    (ContinuousMultilinearMap.cpolynomialAt_uncurry_compContinuousLinearMap (q := x)).contDiffAt
  let L : ContinuousMultilinearMap ℝ (fun _ : Fin k => E) ℝ →L[ℝ] E [⋀^Fin k]→L[ℝ] ℝ :=
    (k.factorial : ℝ)⁻¹ • altCLM k
  have h := L.contDiff.comp (hK.comp hARG)
  have he : (L ∘ K ∘ ARG) = fun H => a.compContinuousLinearMap H := by
    funext H
    let b := a.compContinuousLinearMap H
    change (k.factorial : ℝ)⁻¹ • altCLM k b.toContinuousMultilinearMap = b
    rw [altCLM_of_alt, smul_smul, inv_mul_cancel₀, one_smul]
    exact_mod_cast Nat.factorial_ne_zero k
  rwa [he] at h
end Alt

#print axioms contDiff_precompose_constant_alt

section Smooth
open Set Filter
open scoped Topology

omit [FiniteDimensional ℝ D] in
private theorem chartUnitDerivative :
    (show D →L[ℝ] D from mfderiv ID ID (chartAt D (1 : G)) 1) =
      ContinuousLinearMap.id ℝ D := by
  have h : (⇑(extChartAt ID (1 : G)) : G → D) = chartAt D (1 : G) := by
    rw [extChartAt_coe]
    rfl
  rw [← h,mfderiv_extChartAt_self]
  rfl

set_option backward.isDefEq.respectTransparency false in
omit [FiniteDimensional ℝ D] in
/-- The actual left-invariant extension is smooth in the native manifold
atlas, with no assumptions of compactness or connectedness. -/
theorem extendLeftInvariant_smooth {k : ℕ} (a : Ch26ChevalleyCochain D k) :
    Form.IsSmooth (extendLeftInvariant (G := G) a) := by
  intro p
  let e := chartAt D p
  let c := chartAt D (1 : G)
  let F (yz : D × D) : D := c ((e.symm yz.1)⁻¹ * e.symm yz.2)
  let J : D →L[ℝ] D × D := (0 : D →L[ℝ] D).prod (ContinuousLinearMap.id ℝ D)
  let H (z : D) : D →L[ℝ] D := (fderiv ℝ F (z,z)).comp J
  have hs (z : D) (hz : z ∈ e.target) : ContMDiffAt ID ID ∞ e.symm z :=
    contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas p) hz
  have hc : ContMDiffAt ID ID ∞ c (1 : G) :=
    contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (1 : G)) (mem_chart_source D 1)
  have hf (z : D) (hz : z ∈ e.target) : ContDiffAt ℝ ∞ F (z,z) := by
    let f (yz : D × D) : G := (e.symm yz.1)⁻¹ * e.symm yz.2
    have hg : ContMDiffAt 𝓘(ℝ,D × D) ID ∞ f (z,z) :=
      ((hs z hz).comp (z,z) (ContinuousLinearMap.fst ℝ D D).contDiff.contDiffAt.contMDiffAt).inv.mul
        ((hs z hz).comp (z,z) (ContinuousLinearMap.snd ℝ D D).contDiff.contDiffAt.contMDiffAt)
    have h1 : f (z,z) = 1 := inv_mul_cancel _
    exact ((h1 ▸ hc : ContMDiffAt ID ID ∞ c (f (z,z))).comp (z,z) hg).contDiffAt
  have hH : ContDiffOn ℝ ∞ H e.target := by
    intro z hz
    have hfd := (hf z hz).fderiv_right (m := ∞) (by simp)
    let diag : D →L[ℝ] D × D := (ContinuousLinearMap.id ℝ D).prod (ContinuousLinearMap.id ℝ D)
    have hfd' : ContDiffAt ℝ ∞ (fderiv ℝ F) (diag z) := hfd
    have hh := (hfd'.comp z diag.contDiff.contDiffAt).clm_comp
      (contDiffAt_const : ContDiffAt ℝ ∞ (fun _ : D => J) z)
    exact hh.contDiffWithinAt
  apply ((contDiff_precompose_constant_alt a).comp_contDiffOn hH).congr
  intro z hz
  let q := e.symm z
  let L : D →L[ℝ] D := mfderiv ID ID (𝓛 q⁻¹) q
  let S : D →L[ℝ] D := mfderiv ID ID e.symm z
  let K : D →L[ℝ] D := mfderiv ID ID c (1 : G)
  have hd : H z = L.comp S := by
    let j : D → D × D := fun u => (z,u)
    have hj : HasFDerivAt j J z := (hasFDerivAt_const z z).prodMk (hasFDerivAt_id z)
    have hfj : fderiv ℝ (F ∘ j) z = H z :=
      (((hf z hz).differentiableAt (by simp)).hasFDerivAt.comp z hj).fderiv
    have he : F ∘ j = c ∘ ((𝓛 q⁻¹) ∘ e.symm) := rfl
    rw [he, ← mfderiv_eq_fderiv] at hfj
    have hl := (smoothL (D := D) q⁻¹).mdifferentiableAt (x := q) (by simp)
    have hm := (hs z hz).mdifferentiableAt (by simp)
    have h1 : ((𝓛 q⁻¹) ∘ e.symm) z = 1 := inv_mul_cancel q
    have hK : K = ContinuousLinearMap.id ℝ D := chartUnitDerivative (G := G)
    have hh := mfderiv_comp z
      ((h1 ▸ hc : ContMDiffAt ID ID ∞ c (((𝓛 q⁻¹) ∘ e.symm) z)).mdifferentiableAt (by simp))
      (hl.comp z hm)
    have hd' := mfderiv_comp z hl hm
    let C (r : G) : D →L[ℝ] D := mfderiv ID ID c r
    let U : D →L[ℝ] D := mfderiv ID ID ((𝓛 q⁻¹) ∘ e.symm) z
    have hv : U = L.comp S := hd'
    change mfderiv ID ID (c ∘ ((𝓛 q⁻¹) ∘ e.symm)) z = (C (((𝓛 q⁻¹) ∘ e.symm) z)).comp U at hh
    rw [show C (((𝓛 q⁻¹) ∘ e.symm) z) = K from congrArg C h1, hv] at hh
    rw [hK,ContinuousLinearMap.id_comp] at hh
    exact hfj.symm.trans hh
  change (a.compContinuousLinearMap L).compContinuousLinearMap S = a.compContinuousLinearMap (H z)
  rw [hd]
  rfl

/-- The inverse to identity evaluation actually lands in smooth invariant forms. -/
def smoothInvariantFormEquivCochain (k : ℕ) :
    {α : Form D G k // Form.LeftInvariant α ∧ Form.IsSmooth α} ≃ Ch26ChevalleyCochain D k where
  toFun α := α.1 1
  invFun a := ⟨extendLeftInvariant a,extendLeftInvariant_invariant a,extendLeftInvariant_smooth a⟩
  left_inv α := Subtype.ext (extendLeftInvariant_eq_of_invariant α.1 α.2.1)
  right_inv := extendLeftInvariant_atUnit

#print axioms extendLeftInvariant_smooth
#print axioms smoothInvariantFormEquivCochain
end Smooth
end CannasHarness.Smooth.Ch26InvariantExtension
