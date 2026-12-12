import CannasHarness.Chapter26ActualHW20NativeCPProjection
import CannasHarness.Chapter26ActualHW20AffineKernelPullback
import CannasHarness.CodexAIGCChapter01Manifold

/-!
# The printed logarithmic form descends on the actual projectivization

Construct the true alternating tensor in every real affine chart.
Equality on overlaps follows from equality of the two actual pullbacks
and surjectivity of the actual tangent projection. No supplied
compatibility, fixed-space replacement, or projective form is assumed.
-/

set_option autoImplicit false
set_option warningAsError true
set_option quotPrecheck false
set_option maxHeartbeats 5900000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Filter Topology ContinuousAlternatingMap
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch26HW20NativeCP
open Ch21HW16 Ch26HW20Hopf
open scoped CannasHarness.Smooth.Ch21HW16
open scoped CannasHarness.Smooth.Ch26HW20NativeCP

variable {n : ℕ}
local notation "N" => Fin (n+1)
local notation "EV" => EuclideanSpace ℂ N
local notation "A" => EuclideanSpace ℂ (Fin n)
local notation "P" => HW20NativeCP n
local notation "F" => HW20CPModel n
local notation "IP" => 𝓘(ℝ,F)
local notation "IA" => 𝓘(ℝ,A)
local notation "IE" => 𝓘(ℝ,EV)

/-- The real-valued original normalized homogeneous curvature,
on the literal punctured Euclidean space. -/
def hw20HomogeneousRealFS (n : ℕ) : Form (EuclideanSpace ℂ (Fin (n+1)))
    (EuclideanSpace ℂ (Fin (n+1))) 2 :=
  fun z => Complex.reCLM.compContinuousAlternatingMap (homogeneousFS z)

theorem hw20HomogeneousRealFS_eval (z u v : EV) (hz : z ≠ 0) :
    Form.eval₂ (hw20HomogeneousRealFS n) z u v = (homogeneousKernel z u v).im := by
  change (homogeneousFS z ![u,v]).re = _
  rw [homogeneousFS_eval z u v hz,Complex.ofReal_re]

/-- Actual affine kernel as an alternating tensor: pull back along the
actual normalized homogeneous representative with its real derivative. -/
def hw20RealAffineFS (i : N) : Form A A 2 :=
  fun w => (hw20HomogeneousRealFS n (hw20CPRepresentative i w)).compContinuousLinearMap
    (fderiv ℝ (hw20CPRepresentative i) w)

theorem hw20Dehomog_representative (i : N) (w : A) :
    bookDehomog i (hw20CPRepresentative i w) = w := by
  rw [← hw20CPAffine_ray i _ (hw20CPRepresentative_ne_zero i w),hw20CPRay_representative]
  exact (hw20CPAffine i).right_inv (by rw [hw20CPAffine_target]; exact mem_univ w)

private theorem hw20Dehomog_fderiv_representative (i : N) (w : A) :
    (fderiv ℝ (bookDehomog i) (hw20CPRepresentative i w)).comp
      (fderiv ℝ (hw20CPRepresentative i) w) = ContinuousLinearMap.id ℝ A := by
  have h0 : hw20CPRepresentative i w i ≠ 0 := by rw [hw20CPRepresentative_pivot]; exact one_ne_zero
  have hf := (bookDehomog_contDiffAt_real i _ h0).differentiableAt (by simp)
  have hg := (hw20CPRepresentative_smooth i).contDiffAt.differentiableAt (x := w) (by simp)
  have hi : (bookDehomog i ∘ hw20CPRepresentative i) = id :=
    funext fun v => hw20Dehomog_representative i v
  have hd := fderiv_comp w hf hg
  rw [hi,fderiv_id] at hd
  exact hd.symm

theorem hw20RealAffineFS_eval (i : N) (w u v : A) :
    Form.eval₂ (hw20RealAffineFS i) w u v = (bookAffineFSKernel w u v).im := by
  let r := hw20CPRepresentative i w
  let D := fderiv ℝ (hw20CPRepresentative i) w
  have hr : r i ≠ 0 := by change hw20CPRepresentative i w i ≠ 0; rw [hw20CPRepresentative_pivot]; exact one_ne_zero
  have hh := congrArg Complex.re (homework20_2_actual_affine_FS_pullback i r (D u) (D v) hr)
  have he := hw20Dehomog_fderiv_representative i w
  have he₁ : fderiv ℝ (bookDehomog i) r (D u) = u :=
    congrArg (fun L : A →L[ℝ] A => L u) he
  have he₂ : fderiv ℝ (bookDehomog i) r (D v) = v :=
    congrArg (fun L : A →L[ℝ] A => L v) he
  have hB : (homogeneousFS r ![D u,D v]).re = (bookAffineFSKernel w u v).im := by
    rw [hw20Dehomog_representative i w, he₁, he₂, Complex.ofReal_re] at hh
    exact hh
  change (homogeneousFS r (D ∘ ![u,v])).re = _
  have hd' : D ∘ ![u,v] = ![D u,D v] := by
    funext k
    fin_cases k <;> rfl
  rwa [hd']

/-- The actual two-tensor read through a specified true affine chart. -/
def hw20NativeCPChartForm (i : N) : Form F P 2 :=
  Form.pullback (E := F) (hw20CPAffine i) (hw20RealAffineFS i)

private theorem hw20NativeCPChartForm_pullback_pair (i : N) (z u v : EV) (hi : z i ≠ 0) :
    Form.eval₂ (Form.pullback (E := EV) (hw20CPProjection n) (hw20NativeCPChartForm i)) z u v =
      Form.eval₂ (hw20HomogeneousRealFS n) z u v := by
  let p := hw20CPProjection n z
  let L : EV →L[ℝ] F := mfderiv IE IP (hw20CPProjection n) z
  let C : F →L[ℝ] A := mfderiv IP IA (hw20CPAffine i) p
  let D : EV →L[ℝ] A := fderiv ℝ (bookDehomog i) z
  have hD : C.comp L = D := hw20CPProjection_mfderiv_chart i z hi
  have hh : C ∘ L ∘ ![u,v] = ![D u,D v] := by
    funext k
    change (C.comp L) (![u,v] k) = ![D u,D v] k
    rw [hD]
    fin_cases k <;> rfl
  change (hw20RealAffineFS i (hw20CPAffine i p)) (C ∘ L ∘ ![u,v]) = _
  rw [hh]
  change Form.eval₂ (hw20RealAffineFS i) (hw20CPAffine i p) (D u) (D v) = _
  rw [hw20RealAffineFS_eval,hw20CPProjection_chart i z hi,hw20HomogeneousRealFS_eval z u v
    (hw20CP_pivot_nonzero i z hi)]
  exact congrArg Complex.im (bookDehomog_real_affine_kernel i z u v hi).symm

/-- The real affine tensors agree on the actual native projective
overlap. Every projective tangent pair lifts through the genuine
submersive derivative at an actual nonzero representative. -/
theorem hw20NativeCPChartForm_agree (i j : N) (p : P)
    (hi : p ∈ (hw20CPAffine i).source) (hj : p ∈ (hw20CPAffine j).source) :
    hw20NativeCPChartForm i p = hw20NativeCPChartForm j p := by
  have hex : ∃ z : EV, z ≠ 0 ∧ hw20CPProjection n z = p :=
    ⟨hw20CPLocalSection i 1 p,hw20CPLocalSection_ne_zero i 1 one_ne_zero p,
      hw20CPLocalSection_right i 1 one_ne_zero p hi⟩
  obtain ⟨z,hz,rfl⟩ := hex
  have hi₀ : z i ≠ 0 := (hw20CPAffine_ray_source i z hz).mp
    ((hw20CPProjection_nonzero z hz) ▸ hi)
  have hj₀ : z j ≠ 0 := (hw20CPAffine_ray_source j z hz).mp
    ((hw20CPProjection_nonzero z hz) ▸ hj)
  let D : EV →L[ℝ] F := mfderiv IE IP (hw20CPProjection n) z
  have hD : Function.Surjective D := hw20CPProjection_mfderiv_surjective z hz
  apply ContinuousAlternatingMap.ext
  intro vs
  obtain ⟨u,hu⟩ := hD (vs 0)
  obtain ⟨v,hv⟩ := hD (vs 1)
  have hs : D ∘ ![u,v] = vs := by
    funext k
    fin_cases k
    · exact hu
    · exact hv
  rw [← hs]
  exact (hw20NativeCPChartForm_pullback_pair i z u v hi₀).trans
    (hw20NativeCPChartForm_pullback_pair j z u v hj₀).symm

def hw20CPChosenPivot (p : P) : N :=
  Classical.choose (hw20CP_pivot_exists p)

theorem hw20CPChosenPivot_mem (p : P) : p ∈ (hw20CPAffine (hw20CPChosenPivot p)).source :=
  Classical.choose_spec (hw20CP_pivot_exists p)

/-- The single global tensor on actual CP, with already proved
compatibility on every actual chart. -/
def hw20NativeCPFS (n : ℕ) : Form (HW20CPModel n) (HW20NativeCP n) 2 :=
  fun p => hw20NativeCPChartForm (hw20CPChosenPivot p) p

theorem hw20NativeCPFS_on_chart (i : N) (p : P) (hp : p ∈ (hw20CPAffine i).source) :
    hw20NativeCPFS n p = hw20NativeCPChartForm i p :=
  hw20NativeCPChartForm_agree (hw20CPChosenPivot p) i p (hw20CPChosenPivot_mem p) hp

/-- The exact original i/2-normalized homogeneous mixed logarithmic
curvature is the pullback by the true global projective projection. -/
theorem hw20NativeCPFS_homogeneous_pullback (z : EV) (hz : z ≠ 0) :
    Form.pullback (E := EV) (hw20CPProjection n) (hw20NativeCPFS n) z =
      hw20HomogeneousRealFS n z := by
  obtain ⟨i,hi⟩ := hw20CP_some_nonzero_pivot z hz
  have he := hw20NativeCPFS_on_chart i _ (hw20CPProjection_chart_source i z hi)
  apply ContinuousAlternatingMap.ext
  intro vs
  have hv : ![vs 0,vs 1] = vs := by funext k; fin_cases k <;> rfl
  rw [← hv]
  have hd := hw20NativeCPChartForm_pullback_pair i z (vs 0) (vs 1) hi
  exact (congrArg (fun H : F [⋀^Fin 2]→L[ℝ] ℝ => H
      ((show EV →L[ℝ] F from mfderiv IE IP (hw20CPProjection n) z) ∘ ![vs 0,vs 1])) he).trans hd

#print axioms hw20HomogeneousRealFS_eval
#print axioms hw20RealAffineFS_eval
#print axioms hw20NativeCPChartForm_agree
#print axioms hw20NativeCPFS_on_chart
#print axioms hw20NativeCPFS_homogeneous_pullback
end CannasHarness.Smooth.Ch26HW20NativeCP
