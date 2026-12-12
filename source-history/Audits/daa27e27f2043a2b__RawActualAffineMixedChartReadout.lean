import CannasHarness.Chapter28ActualAffineMixedChartReadout

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
noncomputable section
open Set Function BigOperators
namespace RawActualAffineMixedChartReadout
open CannasHarness.Chapter28ActualMixedOrbitCenterSaturation
open CannasHarness.Chapter28ActualAffineMixedChartReadout

local notation "Z" => SignedCell Unit Unit Unit
local notation "V" => (ℝ×ℝ)
local notation "D" => (V→L[ℝ]ℝ)

private def Φ : (Unit→ℝ)≃L[ℝ](Unit→ℝ) := ContinuousLinearEquiv.refl ℝ _
private def Ψ : (Unit→ℂ)≃L[ℝ](Unit→ℂ) := ContinuousLinearEquiv.refl ℝ _
private def E : OpenPartialHomeomorph Z Z := (Homeomorph.refl Z).toOpenPartialHomeomorph
private def f (_:Unit) : V := (1,0)
private def u (a:Unit→ℤ) : V := (0,a ())
private def Q (w:Unit→ℂ) : D :=
  Complex.normSq (w ()) • ((2:ℝ)•ContinuousLinearMap.fst ℝ ℝ ℝ-(7:ℝ)•ContinuousLinearMap.snd ℝ ℝ ℝ)
private def L : (Unit→ℝ)→L[ℝ]D :=
  (ContinuousLinearMap.toSpanSingleton ℝ (ContinuousLinearMap.fst ℝ ℝ ℝ)).comp
    (ContinuousLinearMap.proj ())
private def μ (z:Z) : D := L z.2.1+Q z.2.2
private def p : Z := ((),0,0)
private def b (g:Unit) : Z := (g,0,0)

private theorem hQ : Continuous Q :=
  (Complex.continuous_normSq.comp (show Continuous (fun w:Unit→ℂ↦w ()) from
    continuous_apply ())).smul continuous_const
private theorem hQ0 : Q 0=0 := by simp [Q]
private theorem hRaw (z:Z) (_hz:z∈E.source) :
    μ (E z)-μ p=L z.2.1+Q z.2.2 := by
  change μ z-μ p=_
  have hp : μ p=0 := by simp [μ,p,hQ0]
  rw [hp,sub_zero]
  rfl
private theorem hLf (y:Unit→ℝ) (j:Unit) : L y (f j)=Φ y j := by
  cases j
  simp [L,f,Φ,ContinuousLinearMap.toSpanSingleton_apply]
private theorem hLu (y:Unit→ℝ) (a:Unit→ℤ) : L y (u a)=0 := by
  simp [L,u,ContinuousLinearMap.toSpanSingleton_apply]
private theorem hQu (w:Unit→ℂ) (a:Unit→ℤ) :
    Q w (u a)=-((7:ℝ)*∑i:Unit,(a i:ℝ)*Complex.normSq (Ψ w i)) := by
  simp [Q,u,Ψ]
  ring

/-- The free component has a genuinely nonzero quadratic term;
the real chart point moves from free coordinate 5 to 3, without
changing its complex direction. -/
theorem raw_nonzero_free_shear_value :
    let T := actualAffineSignedCoordinateChange (G:=Unit) Φ Ψ Q f hQ
    let z : Z := ((),(fun _↦5),(fun _↦1))
    (T z).2.1 ()=3 ∧ (T z).2.2 ()=1 := by
  change (5-Q (fun _↦(1:ℂ)) (1,0)=3) ∧ (1:ℂ)=1
  refine ⟨?_,rfl⟩
  norm_num [Q]

/-- Exact local moment coordinate readout after the actual chart
composition, including a nonzero free quadratic term. -/
theorem raw_nonzero_free_shear_full_readout :
    let C := actualAffineSignedChart Φ Ψ Q f hQ E
    (∀ z∈C.source, μ (C z) (1,0)-μ p (1,0)=z.2.1 ()) ∧
    (∀ z∈C.source,∀ a:Unit→ℤ,μ (C z) (u a)-μ p (u a)=
      -((7:ℝ)*(a ():ℝ)*Complex.normSq (z.2.2 ()))) := by
  obtain ⟨_hA,_hC,hF,hW⟩ := actualAffineSignedChart_readout Φ Ψ Q f hQ E μ p b L u (7:ℝ)
    hQ0 (fun _↦mem_univ _) (fun _↦rfl) hRaw hLf hLu hQu
  refine ⟨fun z hz↦hF z hz (),?_⟩
  intro z hz a
  simpa only [Fintype.sum_unique,mul_assoc] using hW z hz a

end RawActualAffineMixedChartReadout

#print axioms CannasHarness.Chapter28ActualAffineMixedChartReadout.actualAffineFreeCorrection_continuous
#print axioms CannasHarness.Chapter28ActualAffineMixedChartReadout.actualAffineSignedChart_target
#print axioms CannasHarness.Chapter28ActualAffineMixedChartReadout.actualAffineSignedChart_axis
#print axioms CannasHarness.Chapter28ActualAffineMixedChartReadout.actualAffineSignedChart_readout
#print axioms RawActualAffineMixedChartReadout.raw_nonzero_free_shear_value
#print axioms RawActualAffineMixedChartReadout.raw_nonzero_free_shear_full_readout

