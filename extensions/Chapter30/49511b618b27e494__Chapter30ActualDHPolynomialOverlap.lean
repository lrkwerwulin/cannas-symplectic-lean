import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.OpenPos

/-! Uniqueness of the actual polynomial density of the same
measure on intersecting open moment windows. Almost-everywhere
equality is upgraded via actual positive-open Lebesgue mass,
not by postulating compatible polynomial witnesses. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Polynomial ENNReal
namespace CannasHarness.Smooth.Ch30BookCircle

def BookDHOnWindow (ν : Measure ℝ) (U : Set ℝ) (P : ℝ[X]) : Prop :=
  (∀ x∈U,0≤P.eval x) ∧
    ν.restrict U=((volume : Measure ℝ).restrict U).withDensity (fun x => ENNReal.ofReal (P.eval x))

theorem book_DH_on_window_restrict (ν : Measure ℝ) (U V : Set ℝ) (P : ℝ[X])
    (hV : MeasurableSet V) (hVU : V⊆U) (hU : BookDHOnWindow ν U P) :
    BookDHOnWindow ν V P := by
  refine ⟨fun x hx => hU.1 x (hVU hx),?_⟩
  have h := congrArg (fun τ : Measure ℝ => τ.restrict V) hU.2
  change (ν.restrict U).restrict V =
    (((volume : Measure ℝ).restrict U).withDensity _).restrict V at h
  rw [Measure.restrict_restrict hV,restrict_withDensity hV,Measure.restrict_restrict hV,
    inter_eq_left.mpr hVU] at h
  exact h

theorem actual_book_DH_polynomials_agree_on_overlap (ν : Measure ℝ)
    (U V : Set ℝ) (P Q : ℝ[X]) (hU : IsOpen U) (hV : IsOpen V)
    (hUV : (U∩V).Nonempty) (hP : BookDHOnWindow ν U P) (hQ : BookDHOnWindow ν V Q) :
    P=Q := by
  let W := U∩V
  have hW : IsOpen W := hU.inter hV
  have hp : BookDHOnWindow ν W P := book_DH_on_window_restrict ν U W P hW.measurableSet inter_subset_left hP
  have hq : BookDHOnWindow ν W Q := book_DH_on_window_restrict ν V W Q hW.measurableSet inter_subset_right hQ
  let f : ℝ→ℝ≥0∞ := fun x => ENNReal.ofReal (P.eval x)
  let g : ℝ→ℝ≥0∞ := fun x => ENNReal.ofReal (Q.eval x)
  have hF : Continuous f := ENNReal.continuous_ofReal.comp P.continuous
  have hG : Continuous g := ENNReal.continuous_ofReal.comp Q.continuous
  have he : f=ᵐ[(volume : Measure ℝ).restrict W] g :=
    (withDensity_eq_iff_of_sigmaFinite hF.measurable.aemeasurable hG.measurable.aemeasurable).mp
      (hp.2.symm.trans hq.2)
  have hOn : EqOn f g W := Measure.eqOn_open_of_ae_eq he hW hF.continuousOn hG.continuousOn
  have hReal : EqOn (fun x => P.eval x) (fun x => Q.eval x) W := by
    intro x hx
    have h := congrArg ENNReal.toReal (hOn hx)
    simpa only [f,g,ENNReal.toReal_ofReal (hp.1 x hx),ENNReal.toReal_ofReal (hq.1 x hx)] using h
  obtain ⟨x,hx⟩ := hUV
  obtain ⟨a,b,hx',hAB⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hW.mem_nhds hx)
  exact Polynomial.eq_of_infinite_eval_eq P Q
    ((Set.Ioo_infinite (hx'.1.trans hx'.2)).mono (fun y hy => hReal (hAB hy)))

#print axioms book_DH_on_window_restrict
#print axioms actual_book_DH_polynomials_agree_on_overlap
end CannasHarness.Smooth.Ch30BookCircle
