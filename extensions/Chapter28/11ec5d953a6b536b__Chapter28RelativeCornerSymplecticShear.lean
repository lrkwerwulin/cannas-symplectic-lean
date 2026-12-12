import CannasHarness.Chapter28RelativeCornerPhaseAngleDerivative
import Mathlib.Analysis.Calculus.TangentCone.Real
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 14000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Metric Topology
open scoped ContDiff BigOperators
namespace CannasHarness.Chapter28RelativeCornerSymplecticShear

variable {ι : Type} [Fintype ι]
local notation "V" => (ι→ℝ)

/-- The literal real finite torus-momentum pairing. -/
def cornerDot (x y : V) : ℝ := ∑i : ι,x i*y i

/-- Ordered as (angle, momentum), with the convention β·u − α·v
from the actual product chart. -/
def cornerCanonicalTensor (v w : V×V) : ℝ :=
  cornerDot w.2 v.1-cornerDot v.2 w.1

/-- Differential of a shift of the angle by a function of momentum. -/
def cornerAngleShear (A : V→L[ℝ]V) (v : V×V) : V×V := (v.1+A v.2,v.2)

theorem cornerAngleShear_expansion (A : V→L[ℝ]V) (v w : V×V) :
    cornerCanonicalTensor (cornerAngleShear A v) (cornerAngleShear A w)=
      cornerCanonicalTensor v w+cornerDot w.2 (A v.2)-cornerDot v.2 (A w.2) := by
  unfold cornerCanonicalTensor cornerAngleShear cornerDot
  simp only [Pi.add_apply,mul_add,Finset.sum_add_distrib]
  ring

/-- Exact symplectic shear criterion, with fixed sign. -/
theorem cornerAngleShear_symplectic_iff (A : V→L[ℝ]V) :
    (∀v w,cornerCanonicalTensor (cornerAngleShear A v) (cornerAngleShear A w)=
      cornerCanonicalTensor v w) ↔
    (∀x y,cornerDot y (A x)=cornerDot x (A y)) := by
  constructor
  · intro h x y
    have h' := h (0,x) (0,y)
    rw [cornerAngleShear_expansion] at h'
    linarith
  · intro h v w
    rw [cornerAngleShear_expansion,h v.2 w.2]
    ring

theorem continuous_cornerDot_right (a : V) : Continuous (fun b : V ↦ cornerDot a b) := by
  unfold cornerDot
  exact continuous_finsetSum _ (fun i _↦continuous_const.mul (continuous_apply i))

/-- The actual relative derivative of the angle lift remains a
symplectic shear at closure points. No implication relies on open
smoothness outside D, nor on a freely assigned boundary derivative. -/
theorem cornerAngleShear_within_of_dense_regular
    (τ : V→V) (D S : Set V) (hτ : ContDiffOn ℝ ∞ τ D)
    (hU : UniqueDiffOn ℝ D) (hS : IsOpen S) (hSD : S⊆D) (hD : D⊆closure S)
    (hSym : ∀q∈S,∀v w,
      cornerCanonicalTensor (cornerAngleShear (fderiv ℝ τ q) v) (cornerAngleShear (fderiv ℝ τ q) w)=
        cornerCanonicalTensor v w) :
    ∀q∈D,∀v w,
      cornerCanonicalTensor (cornerAngleShear (fderivWithin ℝ τ D q) v)
          (cornerAngleShear (fderivWithin ℝ τ D q) w)=cornerCanonicalTensor v w := by
  intro q hq
  apply (cornerAngleShear_symplectic_iff (fderivWithin ℝ τ D q)).mpr
  intro u v
  let B := fderivWithin ℝ τ D
  let g := fun q' : V ↦ cornerDot v (B q' u)-cornerDot u (B q' v)
  have hB : ContinuousOn B D := hτ.continuousOn_fderivWithin hU (by simp)
  have h1 := (continuous_cornerDot_right v).comp_continuousOn
    ((ContinuousLinearMap.apply ℝ V u).continuous.comp_continuousOn hB)
  have h2 := (continuous_cornerDot_right u).comp_continuousOn
    ((ContinuousLinearMap.apply ℝ V v).continuous.comp_continuousOn hB)
  have hG : ContinuousOn g D := h1.sub h2
  have h0 : MapsTo g S ({(0:ℝ)} : Set ℝ) := by
    intro x hx
    apply mem_singleton_iff.mpr
    apply sub_eq_zero.mpr
    have he : B x = fderiv ℝ τ x := fderivWithin_of_mem_nhds
      (mem_of_superset (hS.mem_nhds hx) hSD)
    change cornerDot v (B x u)=cornerDot u (B x v)
    rw [he]
    exact (cornerAngleShear_symplectic_iff (fderiv ℝ τ x)).mp (hSym x hx) u v
  have hv := ((hG q hq).mono hSD).mem_closure (hD hq) h0
  have hn : g q=0 := by simpa only [isClosed_singleton.closure_eq,mem_singleton_iff] using hv
  exact sub_eq_zero.mp hn

/-- The genuine box coordinates on a period-one local corner; R is
the upper moment bound (for radii r take R=r²). -/
def finiteHalfMomentCorner (R : ℝ) : Set V :=
  Set.pi univ (fun _ : ι ↦ Ico 0 R)

def finitePositiveMomentCorner (R : ℝ) : Set V :=
  Set.pi univ (fun _ : ι ↦ Ioo 0 R)

theorem finitePositiveMomentCorner_isOpen (R : ℝ) :
    IsOpen (finitePositiveMomentCorner (ι:=ι) R) :=
  isOpen_set_pi finite_univ fun _ _↦isOpen_Ioo

omit [Fintype ι] in
theorem finitePositiveMomentCorner_subset_half (R : ℝ) :
    finitePositiveMomentCorner (ι:=ι) R⊆finiteHalfMomentCorner R :=
  fun _ hx i hi↦Ioo_subset_Ico_self (hx i hi)

theorem finiteHalfMomentCorner_uniqueDiff (R : ℝ) (hR : 0<R) :
    UniqueDiffOn ℝ (finiteHalfMomentCorner (ι:=ι) R) := by
  apply uniqueDiffOn_convex (convex_pi fun _ _↦convex_Ico _ _)
  have hSub : finitePositiveMomentCorner (ι:=ι) R⊆interior (finiteHalfMomentCorner R) :=
    interior_maximal (finitePositiveMomentCorner_subset_half R) (finitePositiveMomentCorner_isOpen R)
  refine ⟨fun _↦R/2,hSub (fun _ _↦⟨by linarith,by linarith⟩)⟩

theorem finiteHalfMomentCorner_relBall_subset_closure_positive (R : ℝ) (hR : 0<R)
    (c : V) (e : ℝ) :
    Metric.ball c e∩finiteHalfMomentCorner R⊆closure (Metric.ball c e∩finitePositiveMomentCorner R) := by
  intro q hq
  apply isOpen_ball.inter_closure
  refine ⟨hq.1,?_⟩
  have h : closure (finitePositiveMomentCorner (ι:=ι) R)=Set.pi univ (fun _ : ι ↦ Icc 0 R) := by
    unfold finitePositiveMomentCorner
    rw [closure_pi_set]
    simp only [closure_Ioo hR.ne]
  rw [h]
  intro i hi
  exact ⟨(hq.2 i hi).1,(hq.2 i hi).2.le⟩

/-- Concrete application to the actual finite relative corner (no
assumed density or unique within derivative). The given regular
symplectic shear relation extends to every corner point. -/
theorem finiteMomentCorner_shear_extends (τ : V→V) (c : V) (e R : ℝ) (hR : 0<R)
    (hτ : ContDiffOn ℝ ∞ τ (Metric.ball c e∩finiteHalfMomentCorner R))
    (hSym : ∀q∈Metric.ball c e∩finitePositiveMomentCorner R,∀v w,
      cornerCanonicalTensor (cornerAngleShear (fderiv ℝ τ q) v) (cornerAngleShear (fderiv ℝ τ q) w)=
        cornerCanonicalTensor v w) :
    ∀q∈Metric.ball c e∩finiteHalfMomentCorner R,∀v w,
      cornerCanonicalTensor (cornerAngleShear (fderivWithin ℝ τ (Metric.ball c e∩finiteHalfMomentCorner R) q) v)
       (cornerAngleShear (fderivWithin ℝ τ (Metric.ball c e∩finiteHalfMomentCorner R) q) w)=cornerCanonicalTensor v w := by
  have hU : UniqueDiffOn ℝ (Metric.ball c e∩finiteHalfMomentCorner R) := by
    rw [inter_comm]
    exact (finiteHalfMomentCorner_uniqueDiff R hR).inter isOpen_ball
  exact cornerAngleShear_within_of_dense_regular τ _ _ hτ hU
    (isOpen_ball.inter (finitePositiveMomentCorner_isOpen R))
    (inter_subset_inter_right _ (finitePositiveMomentCorner_subset_half R))
    (finiteHalfMomentCorner_relBall_subset_closure_positive R hR c e) hSym
end CannasHarness.Chapter28RelativeCornerSymplecticShear
