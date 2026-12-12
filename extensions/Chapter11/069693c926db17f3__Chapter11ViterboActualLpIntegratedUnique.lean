import CannasHarness.Chapter11ViterboActualLpIntegratedODE

/-! Uniqueness of the actual finite-energy cyclic integral solution,
on the genuine interval, from a reverse variation of constants. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 65000000
set_option synthInstance.maxHeartbeats 300000
noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped ContDiff ENNReal

namespace CannasHarness.Smooth.Ch11ViterboActualLpIntegratedUnique
open Ch11ViterboSmoothLinearRotation Ch11ViterboActualSmoothPeriodicInverse
open Ch11ViterboActualPeriodicLpRepresentative Ch11ViterboActualLpIntegratedODE
open Ch11ViterboActualIntegrableProductRule

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def ActualViterboCyclicIntegralSolution (J : E→L[ℝ]E) (k T : ℝ)
    (f x : ℝ→E) : Prop :=
  ContinuousOn x (Icc 0 T) ∧ x T=x 0 ∧
    ∀ s t : ℝ, 0≤s → s≤t → t≤T →
      x t-x s=∫ u in s..t,actualViterboIntegratedVelocity J k f x u

theorem actual_viterbo_integrated_velocity_operator_eq (J : E→L[ℝ]E)
    (hJ : ∀v,J (J v)=-v) (k : ℝ) (f x : ℝ→E) (u : ℝ) :
    -J (actualViterboIntegratedVelocity J k f x u)+k•x u=f u := by
  unfold actualViterboIntegratedVelocity
  rw [map_sub,map_smul,hJ,hJ]
  module

variable [CompleteSpace E]

theorem actual_viterbo_Lp_integrated_ode_rotation_identity (J : E→L[ℝ]E)
    (hJ : ∀v,J (J v)=-v) (k T : ℝ) (f : ActualViterboLpForcing E T)
    (y : ℝ→E) (hy : ActualViterboCyclicIntegralSolution J k T f y)
    {t : ℝ} (ht : t∈Icc (0:ℝ) T) :
    actualViterboRotation J (k*t) (y t)=y 0+actualViterboPrimitive J k f t := by
  let A := fun s=>actualViterboRotation J (k*s)
  let D := fun s=>k•J.comp (A s)
  let g := actualViterboIntegratedVelocity J k f y
  have hA : Continuous A := (actual_viterbo_rotation_smooth J k).continuous
  have hD : Continuous D := continuous_const.smul (continuous_const.clm_comp hA)
  have hDer (u : ℝ) : HasDerivAt A (D u) u := actual_viterbo_rotation_derivative J hJ k u
  have hg : IntervalIntegrable g volume 0 t :=
    actual_viterbo_integrated_velocity_intervalIntegrable J k T f y hy.1 le_rfl ht.1 ht.2
  have hrep {u : ℝ} (hu0 : 0≤u) (huT : u≤T) :
      y u=y 0+∫ v in (0:ℝ)..u,g v := by
    rw [←hy.2.2 0 u le_rfl hu0 huT]
    abel
  have hA0 : A 0 (y 0)=y 0 := by simp [A]
  change A t (y t)=y 0+actualViterboPrimitive J k f t
  have hProd := actual_viterbo_integrable_product_rule ht.1 A D hA hD hDer g hg (y 0)
  rw [←hrep ht.1 ht.2,hA0] at hProd
  have hInt : (∫ u in (0:ℝ)..t,D u (y 0+∫ v in (0:ℝ)..u,g v)+A u (g u))=
      actualViterboPrimitive J k f t := by
    apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le ht.1] at hu
    change D u (y 0+∫ v in (0:ℝ)..u,g v)+A u (g u)=A u (J (f u))
    rw [←hrep hu.1 (hu.2.trans ht.2)]
    change k•J (A u (y u))+A u (J (f u)-k•J (y u))=A u (J (f u))
    have hc (v : E) : J (A u v)=A u (J v) := by
      simp only [A,actual_viterbo_rotation_eval,map_add,map_smul]
    rw [hc,map_sub,map_smul]
    abel
  rw [hInt] at hProd
  exact (sub_eq_iff_eq_add'.mp hProd)

theorem actual_viterbo_Lp_integrated_ode_eqOn_unique (J : E→L[ℝ]E)
    (hJ : ∀v,J (J v)=-v) (k T : ℝ) (hT : 0≤T)
    (hn : Real.cos (k*T)≠1 ∨ Real.sin (k*T)≠0) (f : ActualViterboLpForcing E T)
    (y : ℝ→E) (hy : ActualViterboCyclicIntegralSolution J k T f y) :
    EqOn y (actualViterboPeriodicInverse J k T f) (Icc 0 T) := by
  let P := actualViterboPrimitive J k f
  have heT := actual_viterbo_Lp_integrated_ode_rotation_identity J hJ k T f y hy
    (right_mem_Icc.mpr hT)
  rw [hy.2.1] at heT
  have hM : actualViterboMonodromy J (k*T) (y 0)=P T := by
    change actualViterboRotation J (k*T) (y 0)-y 0=P T
    rw [heT]
    abel
  have h0 : y 0=actualViterboMonodromyInverse J (k*T) (P T) := by
    rw [←hM]
    exact (actual_viterbo_monodromy_left_inverse J hJ hn _).symm
  intro t ht
  have hv := actual_viterbo_Lp_integrated_ode_rotation_identity J hJ k T f y hy ht
  rw [h0] at hv
  change y t=actualViterboRotation J ((-k)*t)
    (actualViterboMonodromyInverse J (k*T) (P T)+P t)
  rw [←hv,neg_mul]
  exact (actual_viterbo_rotation_left_inverse J hJ _ _).symm

theorem actual_viterbo_Lp_integrated_ode_exists_unique (J : E→L[ℝ]E)
    (hJ : ∀v,J (J v)=-v) (k T : ℝ) (hT : 0≤T)
    (hn : ∀m : ℤ,(m:ℝ)*(2*Real.pi)≠k*T) (f : ActualViterboLpForcing E T) :
    let x := actualViterboPeriodicInverse J k T f
    ActualViterboCyclicIntegralSolution J k T f x ∧
      MemLp (actualViterboIntegratedVelocity J k f x) 2 (actualViterboPeriodMeasure T) ∧
      ∀ y,ActualViterboCyclicIntegralSolution J k T f y → EqOn y x (Icc 0 T) := by
  let x := actualViterboPeriodicInverse J k T f
  have hNR : Real.cos (k*T)≠1 ∨ Real.sin (k*T)≠0 := by
    left
    intro hc
    obtain ⟨m,hm⟩ := (Real.cos_eq_one_iff _).mp hc
    exact hn m hm
  have hx : ContinuousOn x (Icc 0 T) := actual_viterbo_Lp_formula_continuousOn J k T hT f
  refine ⟨⟨hx,actual_viterbo_period_formula_endpoint J hJ k T hNR f,
    ?_⟩,actual_viterbo_integrated_velocity_memLp J k T f x hx,?_⟩
  · intro s t hs hst ht
    exact actual_viterbo_Lp_integrated_ode J hJ k T f hs hst ht
  · intro y hy
    exact actual_viterbo_Lp_integrated_ode_eqOn_unique J hJ k T hT hNR f y hy

#print axioms actual_viterbo_integrated_velocity_operator_eq
#print axioms actual_viterbo_Lp_integrated_ode_rotation_identity
#print axioms actual_viterbo_Lp_integrated_ode_eqOn_unique
#print axioms actual_viterbo_Lp_integrated_ode_exists_unique
end CannasHarness.Smooth.Ch11ViterboActualLpIntegratedUnique

