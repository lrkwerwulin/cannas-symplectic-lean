import CannasHarness.Chapter28ActualMarkedAssociatedProductHomeomorph
import Mathlib.Analysis.Real.Sqrt

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 16500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Topology Metric
namespace CannasHarness.Chapter28ActualMixedModelMomentOrbitCoordinates

/-- Free angular and real momentum factors, and genuine collapsed
complex weight coordinates. No positivity is imposed on the free real
momenta, and zero is included in each collapsed complex coordinate. -/
abbrev StockMixedCell (I J : Type) := (J→Circle)×((J→ℝ)×(I→ℂ))
abbrev StockMixedMomentBase (I J : Type) := (J→ℝ)×(I→Set.Ici (0:ℝ))
abbrev StockMixedGroup (I J : Type) := (J→Circle)×(I→Circle)

variable {I J : Type}

def stockMixedAct (u : StockMixedGroup I J) (p : StockMixedCell I J) : StockMixedCell I J :=
  (u.1*p.1,p.2.1,fun i=>(u.2 i : ℂ)*(p.2.2 i))

@[implicit_reducible]
def stockMixedAction (I J : Type) : MulAction (StockMixedGroup I J) (StockMixedCell I J) where
  smul := stockMixedAct
  one_smul p := by
    apply Prod.ext
    · exact one_mul _
    · apply Prod.ext
      · rfl
      · funext i
        change ((1:Circle):ℂ)*(p.2.2 i)=p.2.2 i
        rw [Circle.coe_one,one_mul]
  mul_smul a b p := by
    apply Prod.ext
    · exact mul_assoc _ _ _
    · apply Prod.ext
      · rfl
      · funext i
        change ((a.2 i*b.2 i:Circle):ℂ)*p.2.2 i=(a.2 i:ℂ)*((b.2 i:ℂ)*p.2.2 i)
        rw [Circle.coe_mul,mul_assoc]

def actualMixedMoment (p : StockMixedCell I J) : StockMixedMomentBase I J :=
  (p.2.1,fun i=>⟨‖p.2.2 i‖^2,by
    change 0≤‖p.2.2 i‖^2
    exact sq_nonneg _⟩)

/-- A genuine continuous positive-root section on the WHOLE quadrant,
including all multiple zero-coordinate faces. -/
def actualMixedMomentSection (q : StockMixedMomentBase I J) : StockMixedCell I J :=
  (1,q.1,fun i=>(Real.sqrt (q.2 i : ℝ) : ℂ))

theorem actualMixedMoment_continuous : Continuous (actualMixedMoment (I:=I) (J:=J)) :=
  (continuous_fst.comp continuous_snd).prodMk (continuous_pi (fun i=>
    (((continuous_apply i).comp (continuous_snd.comp continuous_snd)).norm.pow 2).subtype_mk _))

theorem actualMixedMomentSection_continuous : Continuous (actualMixedMomentSection (I:=I) (J:=J)) :=
  continuous_const.prodMk (continuous_fst.prodMk (continuous_pi (fun i=>
    Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp
      (continuous_subtype_val.comp ((continuous_apply i).comp continuous_snd))))))

theorem actualMixedMoment_rightInverse :
    RightInverse (actualMixedMomentSection (I:=I) (J:=J)) actualMixedMoment := by
  intro q
  apply Prod.ext
  · rfl
  · funext i
    apply Subtype.ext
    change ‖(Real.sqrt (q.2 i : ℝ) : ℂ)‖^2 = (q.2 i:ℝ)
    rw [Complex.norm_of_nonneg (Real.sqrt_nonneg _),Real.sq_sqrt (q.2 i).property]

theorem actualMixedMoment_invariant (a : StockMixedGroup I J) (z : StockMixedCell I J) :
    actualMixedMoment (stockMixedAct a z)=actualMixedMoment z := by
  apply Prod.ext
  · rfl
  · funext i
    apply Subtype.ext
    change ‖(a.2 i : ℂ)*(z.2.2 i)‖^2=‖z.2.2 i‖^2
    rw [norm_mul,Circle.norm_coe,one_mul]

theorem same_square_norm_exists_actual_circle_phase (z w : ℂ) (h : ‖z‖^2=‖w‖^2) :
    ∃ u : Circle,(u:ℂ)*z=w := by
  have hN : ‖z‖=‖w‖ := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with hn|hn
    · exact hn
    · linarith only [hn,norm_nonneg z,norm_nonneg w]
  by_cases hz : z=0
  · have hw : w=0 := norm_eq_zero.mp (hN.symm.trans (by simp [hz]))
    exact ⟨1,by simp [hz,hw]⟩
  · let u : Circle := ⟨w/z,mem_sphere_zero_iff_norm.mpr (by
      rw [norm_div,←hN,div_self (norm_ne_zero_iff.mpr hz)])⟩
    exact ⟨u,div_mul_cancel₀ w hz⟩

/-- Fibers are precisely the original actual coordinate-rotation orbits,
including corner fibers and all dimension-zero blocks. -/
theorem actualMixedMoment_fiber_iff_orbit (z w : StockMixedCell I J) :
    actualMixedMoment z=actualMixedMoment w ↔ ∃ a : StockMixedGroup I J,stockMixedAct a z=w := by
  constructor
  · intro h
    have hFree : z.2.1=w.2.1 := congrArg (fun q : StockMixedMomentBase I J=>q.1) h
    have hRad (i:I) : ‖z.2.2 i‖^2=‖w.2.2 i‖^2 :=
      congrArg (fun q : StockMixedMomentBase I J => (q.2 i : ℝ)) h
    choose a ha using fun i : I => same_square_norm_exists_actual_circle_phase _ _ (hRad i)
    refine ⟨(w.1*z.1⁻¹,a),Prod.ext ?_ (Prod.ext hFree (funext ha))⟩
    change (w.1*z.1⁻¹)*z.1=w.1
    simp [mul_assoc]
  · rintro ⟨a,ha⟩
    rw [←ha,actualMixedMoment_invariant]

def actualMixedOrbitSetoid (I J : Type) : Setoid (StockMixedCell I J) :=
  letI := stockMixedAction I J
  MulAction.orbitRel (StockMixedGroup I J) (StockMixedCell I J)

theorem actualMixedOrbitSetoid_iff (z w : StockMixedCell I J) :
    (actualMixedOrbitSetoid I J).r z w ↔ actualMixedMoment z=actualMixedMoment w := by
  letI := stockMixedAction I J
  change (MulAction.orbitRel (StockMixedGroup I J) (StockMixedCell I J)).r z w ↔ _
  rw [MulAction.orbitRel_apply,MulAction.mem_orbit_iff]
  change (∃ a : StockMixedGroup I J,stockMixedAct a w=z) ↔ _
  exact (actualMixedMoment_fiber_iff_orbit w z).symm.trans eq_comm

/-- The actual coordinate-action orbit quotient is homeomorphic to its
actual real/positive squared-radius moment coordinates. -/
def actualMixedMomentOrbitHomeomorph :
    Quotient (actualMixedOrbitSetoid I J) ≃ₜ StockMixedMomentBase I J where
  toFun := Quotient.lift actualMixedMoment (fun z w h=>(actualMixedOrbitSetoid_iff z w).mp h)
  invFun := fun q=>Quotient.mk _ (actualMixedMomentSection q)
  left_inv := by
    intro z
    induction z using Quotient.inductionOn with
    | h z =>
      apply Quotient.sound
      exact (actualMixedOrbitSetoid_iff _ _).mpr (actualMixedMoment_rightInverse _)
  right_inv := actualMixedMoment_rightInverse
  continuous_toFun := actualMixedMoment_continuous.quotient_lift _
  continuous_invFun := continuous_quotient_mk'.comp actualMixedMomentSection_continuous

end CannasHarness.Chapter28ActualMixedModelMomentOrbitCoordinates
