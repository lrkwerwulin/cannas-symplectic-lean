import CannasHarness.Chapter11HoferNativeObservedReebFlowError

/-! An injective smooth observation, compact target, and the
explicit observation/coercivity bounds turn the native pulled-back
error into a true return. The given positive end is indispensable. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open scoped ContDiff Manifold ENNReal Topology
open Set Filter MeasureTheory Manifold
namespace CannasHarness.Smooth.Ch11HoferEnergy
open Ch11HoferHalfStrip Ch27NativeCompactFlow
local notation "P" => CylinderModel
variable {E M V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
local notation "IE" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IV" => 𝓘(ℝ,V)
local notation "IT" => ModelWithCorners.prod IE IR

theorem actual_finite_hofer_native_observed_positive_end_return
    [CompactSpace M] [FirstCountableTopology M]
    (α : Form E M 1) (hα : α.IsSmooth) (R : SmoothVectorField E M)
    (hR : IsReebVectorField α R) (J : M→E→E) (F : NativeHalfStripCRMap α R J)
    (hJ : ∀ p v,Form.eval₁ α p v=0→0≤Form.eval₂ (Form.exteriorDerivative α) p v (J p v))
    (hSeam : ∀ s>0,F.u (s,1)=F.u (s,0))
    (hPer : ∀ s>0,Function.Periodic (fun t : ℝ=>F.a (s,t)) 1)
    (hE : actualOpenDomainHoferEnergy α F.u F.a halfStripBand<(∞ : ℝ≥0∞))
    (hEscape : ∀ C : ℝ,∀ᶠ s in atTop,∀ t∈Icc (0:ℝ) 1,C≤F.a (s,t))
    (Φ : ActualNativeCompleteFlow R) (hΦ : ContMDiff IT IE ∞ Φ.eval)
    (j : M→V) (hj : ContMDiff IE IV ∞ j) (hjInj : Function.Injective j)
    (hBounds : NativeObservedReebEndBounds α R J F.u Φ j) :
    ∃ (L : ℝ) (η : ℝ→M),0<L ∧ Tendsto (nativeHalfSliceAction α F.u) atTop (𝓝 L) ∧
      IsMIntegralCurve (I:=IE) η R.atPoint ∧ Function.Periodic η L ∧ (∃ t,η t≠η 0) := by
  obtain ⟨L,s,hL,hs0,_,hA,_,hU⟩ :=
    actual_finite_hofer_native_observed_pulled_back_L1_error α hα R hR J F hJ hSeam hPer hE hEscape
      Φ hΦ j hj hBounds
  let x := fun n=>F.u (s n,0)
  obtain ⟨p,k,hk,hx⟩ := CompactSpace.tendsto_subseq x
  have hEnd : Tendsto (fun n=>‖j (Φ.eval (x n,-L))-j (x n)‖) atTop (𝓝 0) := by
    have hh := hU.tendsto_at (show (1:ℝ)∈Icc 0 1 from ⟨zero_le_one,le_rfl⟩)
    refine hh.congr ?_
    intro n
    change ‖j (Φ.eval (F.u (s n,1),-L*1))-j (F.u (s n,0))‖=_
    rw [mul_one,hSeam (s n) (hs0 n)]
  have hp0 : Tendsto (fun n=>‖j (Φ.eval (x (k n),-L))-j (x (k n))‖) atTop (𝓝 0) :=
    hEnd.comp hk.tendsto_atTop
  have hC : Continuous (fun p : M=>‖j (Φ.eval (p,-L))-j p‖) :=
    ((hj.continuous.comp (Φ.joint.comp (continuous_id.prodMk continuous_const))).sub hj.continuous).norm
  have hp1 : Tendsto (fun n=>‖j (Φ.eval (x (k n),-L))-j (x (k n))‖) atTop
      (𝓝 ‖j (Φ.eval (p,-L))-j p‖) := hC.continuousAt.tendsto.comp hx
  have hFix : Φ.eval (p,-L)=p := hjInj (sub_eq_zero.mp (norm_eq_zero.mp (tendsto_nhds_unique hp1 hp0)))
  have hReturn : Φ.eval (p,L)=p := by
    calc
      _=Φ.eval (Φ.eval (p,-L),L):=congrArg (fun q=>Φ.eval (q,L)) hFix.symm
      _=Φ.eval (p,L+ -L):=(Φ.time_add _ _ _).symm
      _=_:=by rw [add_neg_cancel,Φ.zero]
  let η := fun t : ℝ=>Φ.eval (p,t)
  have hP : Function.Periodic η L := fun t=>by
    change Φ.eval (p,t+L)=Φ.eval (p,t)
    rw [Φ.time_add, hReturn]
  refine ⟨L,η,hL,hA,Φ.derivative p,hP,?_⟩
  by_contra! hFlat
  have hF : η=(fun _ : ℝ=>p) := funext (fun t=>(hFlat t).trans (Φ.zero p))
  let A : ℝ→L[ℝ]E := mfderiv IR IE η 0
  let I : ℝ→L[ℝ]ℝ := 1
  have hDA : A=I.smulRight (show E from R.atPoint (η 0)) := (Φ.derivative p 0).mfderiv
  have hA0 : A=0 := by
    change (show ℝ→L[ℝ]E from mfderiv IR IE η 0)=0
    rw [hF]
    exact (hasMFDerivAt_const _ _).mfderiv
  have h := congrArg (fun T : ℝ→L[ℝ]E=>T 1) (hDA.symm.trans hA0)
  have h0 : (show E from R.atPoint (η 0))=0 := by
    simpa only [ContinuousLinearMap.smulRight_apply,show I 1=1 from rfl,one_smul,zero_apply] using h
  have hαR := (hR (η 0)).1
  change Form.eval₁ α (η 0) (show E from R.atPoint (η 0))=1 at hαR
  rw [h0] at hαR
  change α (η 0) (![0] : Fin 1→E)=1 at hαR
  rw [(α (η 0)).map_coord_zero 0 rfl] at hαR
  exact zero_ne_one hαR

#print axioms actual_finite_hofer_native_observed_positive_end_return
end CannasHarness.Smooth.Ch11HoferEnergy
