import CannasHarness.Chapter28ActualMomentRadialTransportChartIndependence
import Mathlib.MeasureTheory.Integral.DominatedConvergence

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 17200000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Function Topology Metric MeasureTheory
open scoped ContDiff
namespace CannasHarness.Chapter28ActualRelativeRadialTransportContinuity
open CannasHarness.Chapter28ActualCompactMomentUniformRadialGrid
open CannasHarness.Chapter28ActualFiniteChartTransportRecursion
open CannasHarness.Chapter28ActualRelativePhaseConnectionSegmentTransport
open CannasHarness.Chapter28ActualMomentRadialTransportChartIndependence
variable {E I K : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Literal continuity of transport with varying radial endpoint
in a fixed TRUE chart segment. The clamp is used only for continuity
of the parameter integral and is exactly identity on the true
integration interval; no smooth extension is presumed. -/
theorem actualRelativeRadialTransport_continuous_parameter
    {Q : Type} [TopologicalSpace Q] (R : Set E) (A : E→(E→L[ℝ]ℝ))
    (hA : ContinuousOn A R) (p : E) (q : Q→E) (hq : Continuous q)
    {a b : ℝ} (hab : a≤b)
    (hR : ∀ x:Q,MapsTo (actualMomentRadialPath p (q x)) (Icc a b) R) :
    Continuous (fun x=>actualRelativeConnectionTransport A p (q x-p) a b) := by
  let C (t:ℝ) := max a (min b t)
  have hC : Continuous C := continuous_const.max (continuous_const.min continuous_id)
  have hCI (t:ℝ) : C t∈Icc a b := ⟨le_max_left _ _,max_le hab (min_le_left _ _)⟩
  have hCid (t:ℝ) (ht:t∈Icc a b) : C t=t := by
    unfold C
    rw [min_eq_right ht.2,max_eq_right ht.1]
  let P (x:Q×ℝ) := actualMomentRadialPath p (q x.1) (C x.2)
  have hP : Continuous P := continuous_const.add
    ((hC.comp continuous_snd).smul ((hq.comp continuous_fst).sub continuous_const))
  have hPR : ∀ x:Q×ℝ,P x∈R := fun x=>hR x.1 (hCI x.2)
  let f (x:Q) (t:ℝ) := A (P (x,t)) (q x-p)
  have hf : Continuous f.uncurry :=
    ((continuousOn_iff_continuous_restrict.mp hA).comp (hP.subtype_mk hPR)).clm_apply
      ((hq.comp continuous_fst).sub continuous_const)
  have hF : Continuous (fun x=>∫ t in a..b,f x t) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hf a b
  have hEq : (fun x : Q=>actualRelativeConnectionTransport A p (q x-p) a b)=
      (fun x=>Circle.exp (2*Real.pi*∫ t in a..b,f x t)) := by
    funext x
    unfold actualRelativeConnectionTransport
    congr 2
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hab] at ht
    change A (actualMomentAffinePath p (q x-p) t) (q x-p)=A (actualMomentRadialPath p (q x) (C t)) (q x-p)
    rw [hCid t ht]
    rfl
  rw [hEq]
  exact Circle.exp.continuous.comp (continuous_const.mul hF)

/-- Same finite actual chart labels have continuous assembled
transport wherever they hold for the whole closed pieces. -/
theorem actualRadialConnectionPhase_fixed_chart_continuousOn
    (S : Set E) (U : I→Set E) (g : I→I→E→K→Circle)
    (hg : ∀i j,ContinuousOn (g i j) ((S∩U i)∩U j))
    (A : K→I→E→(E→L[ℝ]ℝ)) (hA : ∀l i,ContinuousOn (A l i) (S∩U i))
    (p : E) (m : ℕ) (hm : 0<m) (start : I) (L : ℕ→I)
    (R : Set E) (hR : R⊆S∩U (L m))
    (hL : ∀ q∈R,∀ k<m,actualRadialGridSegmentIn S U p q m k (L k)) :
    ContinuousOn (fun q=>actualRadialConnectionPhase g A p q m start L) R := by
  rw [continuousOn_iff_continuous_restrict]
  let G (q:R) (k:ℕ) (i j:I) := g i j (actualMomentRadialPath p q.val (actualMomentGridTime m k))
  let T (q:R) (k:ℕ) (i:I) (l:K) :=
    actualRelativeConnectionTransport (A l i) p (q.val-p) (actualMomentGridTime m k) (actualMomentGridTime m (k+1))
  have hCont : ∀ k≤m, Continuous (fun q:R=>actualFiniteChartTransport (G q) (T q) start L k) := by
    intro k hk
    induction k with
    | zero =>
      have hEq : (fun q:R=>actualFiniteChartTransport (G q) (T q) start L 0)=
          (fun _ : R=>g start (L 0) p) := by
        funext q
        change g start (L 0) (actualMomentRadialPath p q.val (actualMomentGridTime m 0))=_
        rw [actualRadialGridPoint_zero]
      rw [hEq]
      exact continuous_const
    | succ k ih =>
      have hk0 : k<m := Nat.lt_of_succ_le hk
      let e (q:R) := actualMomentRadialPath p q.val (actualMomentGridTime m (k+1))
      have hE : Continuous e := continuous_const.add (continuous_const.smul
        (continuous_subtype_val.sub continuous_const))
      have hER (q:R) : e q∈(S∩U (L k))∩U (L (k+1)) := by
        have h1 := (hL q.val q.property k hk0).right
        refine ⟨h1,?_⟩
        rcases hk.eq_or_lt with he|he
        · change actualMomentRadialPath p q.val (actualMomentGridTime m (k+1))∈U (L (k+1))
          rw [he,actualRadialGridPoint_end p q.val m hm]
          exact (hR q.property).2
        · exact (hL q.val q.property (k+1) he).left.2
      have hG' : Continuous (fun q:R=> G q (k+1) (L k) (L (k+1))) :=
        (continuousOn_iff_continuous_restrict.mp (hg (L k) (L (k+1)))).comp (hE.subtype_mk hER)
      have hT' : Continuous (fun q:R=>T q k (L k)) := by
        apply continuous_pi
        intro l
        exact actualRelativeRadialTransport_continuous_parameter (S∩U (L k)) (A l (L k)) (hA l (L k))
          p Subtype.val continuous_subtype_val (actualMomentGridTime_nondecreasing m k)
          (fun q=>hL q.val q.property k hk0)
      change Continuous (fun q:R=>G q (k+1) (L k) (L (k+1))*T q k (L k)*
        actualFiniteChartTransport (G q) (T q) start L k)
      exact (hG'.mul hT').mul (ih hk0.le)
  exact hCont m le_rfl

end CannasHarness.Chapter28ActualRelativeRadialTransportContinuity
