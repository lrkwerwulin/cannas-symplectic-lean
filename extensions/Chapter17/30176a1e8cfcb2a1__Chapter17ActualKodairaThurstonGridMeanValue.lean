import CannasHarness.Chapter17ActualKodairaThurstonGridTelescoping
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Normed.Module.Alternating.Uncurry.Fin
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Topology.Order.Compact

/-! Elementary finite-grid Stokes obstruction on the same complex
Kodaira–Thurston fundamental cube. Everything is ordinary native
Fréchet differentiation and a compact-uniform mean value estimate;
no integration theory is used. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8800000

noncomputable section
open Set Function
open scoped BigOperators ContDiff

namespace CannasHarness.Ch17ActualKodairaThurston

def ktGridAmbientBox : Set KTComplex :=
  ktGridPointFromCoords '' Set.Icc (0 : Fin 4 → ℝ) 1

def ktGridMeshBase {n : ℕ} (x : Fin 4 → Fin n) : KTComplex :=
  ktGridPointFromCoords (fun j => ktGridMeshNode (x j))

theorem ktGridPointFromCoords_continuous : Continuous ktGridPointFromCoords := by
  have e (p q : Fin 4) :
      Continuous (fun x : Fin 4 → ℝ => (⟨x p,x q⟩ : ℂ)) := by
    have g : Continuous (fun x : Fin 4 → ℝ => (x p,x q)) :=
      (continuous_apply p).prodMk (continuous_apply q)
    have h : Continuous (fun x : Fin 4 → ℝ => Complex.equivRealProdCLM.symm (x p,x q)) :=
      Complex.equivRealProdCLM.symm.continuous.comp g
    simpa only [Complex.equivRealProdCLM_symm_apply,← Complex.mk_eq_add_mul_I] using h
  exact (e 0 1).prodMk (e 2 3)

theorem ktGridAmbientBox_isCompact : IsCompact ktGridAmbientBox :=
  isCompact_Icc.image ktGridPointFromCoords_continuous

theorem ktGridAmbientBox_nonempty : ktGridAmbientBox.Nonempty := by
  refine ⟨ktGridPointFromCoords 0,0,?_ ,rfl⟩
  exact ⟨le_rfl,fun _ => zero_le_one⟩

theorem ktGridBasis_norm (q : Fin 4) : ‖ktGridBasis q‖ = 1 := by
  fin_cases q <;> simp [ktGridBasis,Prod.norm_def]

theorem ktGridPointFromCoords_line_real (q : Fin 4) (x : Fin 4 → ℝ) (t : ℝ) :
    ktGridPointFromCoords (Fin.insertNth q (x q+t) (Fin.removeNth q x)) =
      ktGridPointFromCoords x + t • ktGridBasis q := by
  fin_cases q
  · change ktGridComplexPoint (x 0+t) (x 1) (x 2) (x 3) =
      ktGridPointFromCoords x + t • ((1:ℂ),0)
    apply Prod.ext <;> apply Complex.ext <;> simp [ktGridPointFromCoords,ktGridComplexPoint]
  · change ktGridComplexPoint (x 0) (x 1+t) (x 2) (x 3) =
      ktGridPointFromCoords x + t • (Complex.I,0)
    apply Prod.ext <;> apply Complex.ext <;> simp [ktGridPointFromCoords,ktGridComplexPoint]
  · change ktGridComplexPoint (x 0) (x 1) (x 2+t) (x 3) =
      ktGridPointFromCoords x + t • ((0:ℂ),1)
    apply Prod.ext <;> apply Complex.ext <;> simp [ktGridPointFromCoords,ktGridComplexPoint]
  · change ktGridComplexPoint (x 0) (x 1) (x 2) (x 3+t) =
      ktGridPointFromCoords x + t • ((0:ℂ),Complex.I)
    apply Prod.ext <;> apply Complex.ext <;> simp [ktGridPointFromCoords,ktGridComplexPoint]

theorem ktGridMeshBase_face_shift {n : ℕ}
    (q : Fin 4) (x : Fin 4 → Fin n) (t : ℝ) :
    ktGridFacePoint q (ktGridNumericNode n (x q).val+t)
      ((ktGridTripEquiv n).symm (Fin.removeNth q x)) = ktGridMeshBase x + t • ktGridBasis q := by
  rw [← ktGridPointFromCoords_face]
  unfold ktGridFaceCoordinates
  rw [Equiv.apply_symm_apply]
  exact ktGridPointFromCoords_line_real q (fun j => ktGridMeshNode (x j)) t

theorem ktGridMeshBase_line_mem_box {n : ℕ} [NeZero n] (q : Fin 4) (x : Fin 4 → Fin n)
    {t : ℝ} (ht0 : 0 ≤ t) (htn : t ≤ (n:ℝ)⁻¹) :
    ktGridMeshBase x + t • ktGridBasis q ∈ ktGridAmbientBox := by
  let v : Fin 4 → ℝ := fun j => ktGridMeshNode (x j)
  have hn : (0:ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have h0 (j : Fin 4) : 0 ≤ v j := div_nonneg (Nat.cast_nonneg _) hn.le
  have h1 (j : Fin 4) : v j+ (n:ℝ)⁻¹ ≤ 1 := by
    unfold v ktGridMeshNode
    rw [← one_div,← add_div,div_le_iff₀ hn,one_mul]
    exact_mod_cast Nat.succ_le_of_lt (x j).isLt
  refine ⟨Fin.insertNth q (v q+t) (Fin.removeNth q v), ⟨?_,?_⟩,
    ktGridPointFromCoords_line_real q v t⟩
  · change ∀ j, 0 ≤ Fin.insertNth q (v q+t) (Fin.removeNth q v) j
    rw [Fin.forall_iff_succAbove q]
    simp only [Fin.insertNth_apply_same,Fin.insertNth_apply_succAbove,Fin.removeNth_apply]
    exact ⟨add_nonneg (h0 q) ht0,fun i => h0 (q.succAbove i)⟩
  · change ∀ j, Fin.insertNth q (v q+t) (Fin.removeNth q v) j ≤ 1
    rw [Fin.forall_iff_succAbove q]
    simp only [Fin.insertNth_apply_same,Fin.insertNth_apply_succAbove,Fin.removeNth_apply]
    exact ⟨le_trans (add_le_add (le_refl _) htn) (h1 q),
      fun j => le_trans (le_add_of_nonneg_right (inv_nonneg.mpr hn.le)) (h1 (q.succAbove j))⟩

def ktGridEvalScalar (β : KTComplex → (KTComplex [⋀^Fin 3]→L[ℝ] ℝ))
    (q : Fin 4) (w : KTComplex) : ℝ := β w (ktGridFaceBasis q)

def ktGridTruePartials (β : KTComplex → (KTComplex [⋀^Fin 3]→L[ℝ] ℝ))
    (w : KTComplex) (q : Fin 4) : ℝ :=
  fderiv ℝ (ktGridEvalScalar β q) w (ktGridBasis q)

def ktGridTrueSignedDerivative (β : KTComplex → (KTComplex [⋀^Fin 3]→L[ℝ] ℝ))
    (w : KTComplex) : ℝ :=
  ∑ q : Fin 4, (-1 : ℝ)^q.val * ktGridTruePartials β w q

theorem ktGridEvalScalar_contDiff
    (β : KTComplex → (KTComplex [⋀^Fin 3]→L[ℝ] ℝ)) (hβ : ContDiff ℝ 1 β)
    (q : Fin 4) : ContDiff ℝ 1 (ktGridEvalScalar β q) :=
  (ContinuousAlternatingMap.apply ℝ KTComplex ℝ (ktGridFaceBasis q)).contDiff.comp hβ

theorem ktGridTruePartials_continuous
    (β : KTComplex → (KTComplex [⋀^Fin 3]→L[ℝ] ℝ)) (hβ : ContDiff ℝ 1 β) :
    Continuous (ktGridTruePartials β) :=
  continuous_pi fun q =>
    ((ktGridEvalScalar_contDiff β hβ q).continuous_fderiv one_ne_zero).clm_apply continuous_const

theorem ktGridDirectionalDifference_eq_derivative_some
    (β : KTComplex → (KTComplex [⋀^Fin 3]→L[ℝ] ℝ)) (hβ : ContDiff ℝ 1 β)
    (n : ℕ) [NeZero n] (q : Fin 4) (x : Fin 4 → Fin n) :
    ∃ t ∈ Set.Ioo 0 ((n:ℝ)⁻¹), ktGridDirectionalDifference β n q x =
      ktGridTruePartials β (ktGridMeshBase x+t • ktGridBasis q) q := by
  let z := ktGridMeshBase x
  let f := ktGridEvalScalar β q
  let l : ℝ → KTComplex := fun t => z + t • ktGridBasis q
  have hn : (0:ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have hF : ContDiff ℝ 1 f := ktGridEvalScalar_contDiff β hβ q
  have hl (t : ℝ) : HasDerivAt l (ktGridBasis q) t := by
    simpa [l] using ((hasDerivAt_id t).smul_const (ktGridBasis q)).const_add z
  have hd (t : ℝ) : HasDerivAt (f ∘ l) (ktGridTruePartials β (l t) q) t :=
    ((hF.differentiable one_ne_zero (l t)).hasFDerivAt).comp_hasDerivAt t (hl t)
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope (f ∘ l)
    (fun t => ktGridTruePartials β (l t) q) (inv_pos.mpr hn)
    (hF.continuous.comp (continuous_const.add (continuous_id.smul continuous_const))).continuousOn
    (fun t _ => hd t)
  use t,ht
  have hs : ktGridNumericNode n ((x q).val+1) = ktGridNumericNode n (x q).val+(n:ℝ)⁻¹ := by
    simp only [ktGridNumericNode,Nat.cast_add,Nat.cast_one,add_div,one_div]
  have h0 := ktGridMeshBase_face_shift q x 0
  simp only [add_zero,zero_smul] at h0
  simp only [ktGridDirectionalDifference,ktGridFaceScalar,hs,ktGridMeshBase_face_shift,h0]
  change (n:ℝ) * (f (l ((n:ℝ)⁻¹)) - f z) = ktGridTruePartials β (l t) q
  simp only [Function.comp_apply,sub_zero,div_inv_eq_mul] at he
  rw [show l 0 = z by simp [l]] at he
  rw [he,mul_comm]

theorem ktGridTrueSignedDerivative_actual_exterior
    (β : KTComplex → (KTComplex [⋀^Fin 3]→L[ℝ] ℝ)) (hβ : ContDiff ℝ 1 β) (w : KTComplex) :
    (ContinuousAlternatingMap.alternatizeUncurryFin (fderiv ℝ β w)) ktGridBasis =
      ktGridTrueSignedDerivative β w := by
  rw [ContinuousAlternatingMap.alternatizeUncurryFin_apply]
  unfold ktGridTrueSignedDerivative
  refine Finset.sum_congr rfl fun q _ => ?_
  have hh := (ContinuousAlternatingMap.apply ℝ KTComplex ℝ (ktGridFaceBasis q)).hasFDerivAt.comp w
    ((hβ.differentiable one_ne_zero w).hasFDerivAt)
  change HasFDerivAt (ktGridEvalScalar β q) _ w at hh
  unfold ktGridTruePartials
  rw [hh.fderiv,ContinuousLinearMap.comp_apply]
  simp only [← Int.cast_smul_eq_zsmul ℝ,Int.cast_pow,Int.cast_neg,Int.cast_one,smul_eq_mul,
    ContinuousAlternatingMap.apply_apply,ktGridFaceBasis]

#print axioms ktGridMeshBase_line_mem_box
#print axioms ktGridDirectionalDifference_eq_derivative_some
#print axioms ktGridTrueSignedDerivative_actual_exterior

end CannasHarness.Ch17ActualKodairaThurston
