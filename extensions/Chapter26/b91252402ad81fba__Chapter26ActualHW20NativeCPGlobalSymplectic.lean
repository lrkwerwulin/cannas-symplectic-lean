import CannasHarness.Chapter26ActualHW20NativeCPAffineClosedness

/-!
# The actual global CP tensor is smooth, closed and nondegenerate

The first two properties are proved in the existing native quotient
charts via exact pullback of the smooth closed real affine tensors.
Nondegeneracy uses their literal positive mixed value and the actual
chart tangent equivalence.
-/

set_option autoImplicit false
set_option warningAsError true
set_option quotPrecheck false
set_option maxHeartbeats 6500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Filter Topology IsManifold ContinuousAlternatingMap
open scoped ContDiff Manifold InnerProductSpace ComplexConjugate
namespace CannasHarness.Smooth.Ch26HW20NativeCP
open Ch21HW16 Ch26HW20Hopf
open scoped CannasHarness.Smooth.Ch21HW16
open scoped CannasHarness.Smooth.Ch26HW20NativeCP

variable {n : ℕ}
local notation "N" => Fin (n+1)
local notation "A" => EuclideanSpace ℂ (Fin n)
local notation "P" => HW20NativeCP n
local notation "F" => HW20CPModel n
local notation "IP" => 𝓘(ℝ,F)
local notation "IA" => 𝓘(ℝ,A)

/-- In the exact previously validated quotient atlas, the global
form really has the original affine expression after the explicit
linear reindexing. The native chart targets are the full model. -/
theorem hw20NativeCPFS_inChart (p : P) :
    ∃ i : N, (chartAt F p).target = univ ∧
      Form.inChart (hw20NativeCPFS n) p = fun w =>
        (hw20RealAffineFS i (hw20CPReindexLin i w)).compContinuousLinearMap
          ((hw20CPReindexLin i).toContinuousLinearMap.restrictScalars ℝ) := by
  let i : N := Classical.choose (hw16ProjectivePivot_exists p)
  let C := chartAt F p
  let L : F →L[ℝ] A := (hw20CPReindexLin i).toContinuousLinearMap.restrictScalars ℝ
  have hc : C = hw16ProjectiveAffineChart 0 i := rfl
  have ht : C.target = univ := by rw [hc]; rfl
  refine ⟨i,ht,?_⟩
  have hP (w : F) : C.symm w ∈ (hw20CPAffine i).source := by
    have hw : w ∈ C.target := ht.symm ▸ mem_univ w
    have hm := C.map_target hw
    rw [hc] at hm
    rw [hw20CPAffine_source]
    exact hm
  have hEq : ((hw20CPAffine i) ∘ C.symm) = L := by
    funext w
    have hw : w ∈ C.target := ht.symm ▸ mem_univ w
    have hh := C.right_inv hw
    rw [hc] at hh
    change hw20CPReindexLin i ((hw16ProjectiveAffineChart 0 i) (C.symm w)) = L w
    change (hw16ProjectiveAffineChart 0 i) (C.symm w) = w at hh
    rw [hh]
    rfl
  funext w
  have hw : w ∈ C.target := ht.symm ▸ mem_univ w
  have hs : MDifferentiableAt IP IP C.symm w :=
    ((contMDiffOn_chart_symm (I := IP) (n := ∞) (x := p) w hw).contMDiffAt
      (C.open_target.mem_nhds hw)).mdifferentiableAt (by simp)
  have ha := (hw20CPAffine_contMDiffAt i _ (hP w)).mdifferentiableAt (by simp)
  have hchain := mfderiv_comp w ha hs
  let D : F →L[ℝ] F := mfderiv IP IP C.symm w
  let B : F →L[ℝ] A := mfderiv IP IA (hw20CPAffine i) (C.symm w)
  have hD : B.comp D = L :=
    hchain.symm.trans ((congrArg (fun f : F → A => (show F →L[ℝ] A from mfderiv IP IA f w)) hEq).trans
      L.hasFDerivAt.hasMFDerivAt.mfderiv)
  change ((hw20NativeCPFS n (C.symm w)).compContinuousLinearMap D) =
    (hw20RealAffineFS i (L w)).compContinuousLinearMap L
  rw [hw20NativeCPFS_on_chart i _ (hP w)]
  apply ContinuousAlternatingMap.ext
  intro v
  have he : hw20CPAffine i (C.symm w) = L w := congrFun hEq w
  have hd : B ∘ D ∘ v = L ∘ v := by
    funext k
    exact congrArg (fun T : F →L[ℝ] A => T (v k)) hD
  change (hw20RealAffineFS i (hw20CPAffine i (C.symm w))) (B ∘ D ∘ v) =
    (hw20RealAffineFS i (L w)) (L ∘ v)
  rw [he,hd]

theorem hw20NativeCPFS_smooth (n : ℕ) : Form.IsSmooth (hw20NativeCPFS n) := by
  intro p
  obtain ⟨i,ht,he⟩ := hw20NativeCPFS_inChart p
  rw [ht,he]
  let L : HW20CPModel n →L[ℝ] EuclideanSpace ℂ (Fin n) :=
    (hw20CPReindexLin i).toContinuousLinearMap.restrictScalars ℝ
  exact ((ContinuousAlternatingMap.compContinuousLinearMapCLM L).contDiff.comp
    ((hw20RealAffineFS_smooth i).comp L.contDiff)).contDiffOn

theorem hw20NativeCPFS_closed (n : ℕ) : Form.IsClosed (hw20NativeCPFS n) := by
  intro p w _
  obtain ⟨i,ht,he⟩ := hw20NativeCPFS_inChart p
  rw [ht,he,extDerivWithin_univ]
  let L : HW20CPModel n →L[ℝ] EuclideanSpace ℂ (Fin n) :=
    (hw20CPReindexLin i).toContinuousLinearMap.restrictScalars ℝ
  have hL (v : HW20CPModel n) : fderiv ℝ (fun u => L u) v = L := L.hasFDerivAt.fderiv
  have hs := (hw20RealAffineFS_smooth i).contDiffAt.differentiableAt (x := L w) (by simp)
  have hreg : (2 : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤)
  have hd := extDeriv_pullback hs (L.contDiff.contDiffAt (x := w) (n := ∞)) (by simpa using hreg)
  simp only [hL,hw20RealAffineFS_extDeriv_zero,Pi.zero_apply] at hd
  exact hd.trans (by ext v; rfl)

private theorem hw20AffineKernel_mulI_diag (w u : A) :
    (bookAffineFSKernel w u (Complex.I • u)).im =
      ‖u‖^2 / bookAffineFSDen w - ‖inner ℂ w u‖^2 / (bookAffineFSDen w)^2 := by
  let t := inner ℂ w u
  have hj : inner ℂ u w * (Complex.I * inner ℂ w u) =
      Complex.I * (‖t‖^2 : ℝ) := by
    change inner ℂ u w * (Complex.I * t) = _
    have hT : inner ℂ u w = conj t := (inner_conj_symm (𝕜 := ℂ) u w).symm
    rw [hT]
    calc
      conj t * (Complex.I * t) = Complex.I * (t * conj t) := by ring
      _ = _ := by rw [Complex.mul_conj,Complex.normSq_eq_norm_sq]
  have hreal (a b : ℝ) : (Complex.I * (a : ℂ) / (b : ℂ)).im = a / b := by
    rw [mul_div_assoc,← Complex.ofReal_div,Complex.I_mul_im,Complex.ofReal_re]
  have huSelf : inner ℂ u u = (↑(‖u‖^2) : ℂ) := by
    apply Complex.ext
    · exact (inner_self_eq_norm_sq (𝕜 := ℂ) u).trans (Complex.ofReal_re _).symm
    · exact (inner_self_im (𝕜 := ℂ) u).trans (Complex.ofReal_im _).symm
  have hdPow : ((bookAffineFSDen w : ℝ) : ℂ)^2 = (↑((bookAffineFSDen w)^2) : ℂ) :=
    (Complex.ofReal_pow (bookAffineFSDen w) 2).symm
  unfold bookAffineFSKernel
  rw [inner_smul_right,inner_smul_right,huSelf,hj,hdPow]
  simp only [Complex.sub_im,hreal,t]

/-- Strict positivity of the tested original local alternating form,
from Cauchy–Schwarz and the exact additive 1 in its denominator. -/
theorem hw20RealAffineFS_positive (i : N) (w u : A) (hu : u ≠ 0) :
    0 < Form.eval₂ (hw20RealAffineFS i) w u (Complex.I • u) := by
  rw [hw20RealAffineFS_eval,hw20AffineKernel_mulI_diag]
  let s := bookAffineFSDen w
  have hs : 0 < s := by
    change 0 < ‖w‖^2 + 1
    positivity
  have hC : ‖inner ℂ w u‖^2 ≤ ‖w‖^2 * ‖u‖^2 :=
    (pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm w u) 2).trans_eq (by ring)
  have hQ : 0 < ‖u‖^2 := pow_pos (norm_pos_iff.mpr hu) _
  have hN : 0 < ‖u‖^2*s - ‖inner ℂ w u‖^2 := by
    change 0 < ‖u‖^2 * (‖w‖^2+1) - ‖inner ℂ w u‖^2
    nlinarith
  have he : ‖u‖^2/s - ‖inner ℂ w u‖^2/s^2 = (‖u‖^2*s - ‖inner ℂ w u‖^2)/s^2 := by
    field_simp [hs.ne']
  change 0 < ‖u‖^2/s - ‖inner ℂ w u‖^2/s^2
  rw [he]
  exact div_pos hN (pow_pos hs _)

theorem hw20NativeCPFS_nondegenerate (n : ℕ) : Form.IsNondegenerate (hw20NativeCPFS n) := by
  intro p u hu
  obtain ⟨i,hi⟩ := hw20CP_pivot_exists p
  let C := hw20CPAffine i
  let D : HW20CPModel n →L[ℝ] EuclideanSpace ℂ (Fin n) :=
    mfderiv 𝓘(ℝ,HW20CPModel n) 𝓘(ℝ,EuclideanSpace ℂ (Fin n)) C p
  have hd : C.MDifferentiable 𝓘(ℝ,HW20CPModel n) 𝓘(ℝ,EuclideanSpace ℂ (Fin n)) :=
    ⟨fun q hq => ((hw20CPAffine_contMDiffAt i q hq).mdifferentiableAt (by simp)).mdifferentiableWithinAt,
      fun q _ => ((hw20CPAffine_symm_contMDiff i q).mdifferentiableAt (by simp)).mdifferentiableWithinAt⟩
  have hD : Function.Bijective D := hd.mfderiv_bijective hi
  by_contra h
  have hp : D u ≠ 0 := fun he => h (hD.injective (he.trans D.map_zero.symm))
  obtain ⟨v,hv⟩ := hD.surjective (Complex.I • D u)
  have h0 := hu v
  unfold Form.eval₂ at h0
  rw [hw20NativeCPFS_on_chart i _ hi] at h0
  change (hw20RealAffineFS i (C p)) (D ∘ ![u,v]) = 0 at h0
  have he : D ∘ ![u,v] = ![D u,D v] := by funext j; fin_cases j <;> rfl
  rw [he,hv] at h0
  exact (hw20RealAffineFS_positive i (C p) (D u) hp).ne' h0

/-- The globally defined true Fubini--Study form on the same native CP. -/
def hw20OriginalFubiniStudy (n : ℕ) : SymplecticForm (HW20CPModel n) (HW20NativeCP n) where
  form := hw20NativeCPFS n
  isSymplectic := ⟨hw20NativeCPFS_smooth n,hw20NativeCPFS_closed n,hw20NativeCPFS_nondegenerate n⟩

#print axioms hw20NativeCPFS_inChart
#print axioms hw20NativeCPFS_smooth
#print axioms hw20NativeCPFS_closed
#print axioms hw20RealAffineFS_positive
#print axioms hw20NativeCPFS_nondegenerate
#print axioms hw20OriginalFubiniStudy
end CannasHarness.Smooth.Ch26HW20NativeCP
