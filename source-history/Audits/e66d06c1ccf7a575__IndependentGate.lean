import CannasHarness.Chapter30ActualPrincipalCouplingCoefficient
import Mathlib.Tactic.NormNum

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 20000000
noncomputable section
open Set Function Topology Manifold TopologicalSpace Matrix
open scoped ContDiff Manifold CannasHarness.Smooth.Ch30BookCircle

namespace CannasHarness.Smooth.Ch30BookCircle.RawAudit
open Ch30ActualCircleCoupling
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IC" => 𝓘(ℝ,StockCircleModel)

/-- Direct book exponent and the genuine inverse on the exact cut. -/
theorem raw_original_book_open_turn :
    (actualBookOpenTurn : Set ℝ)=Ioo 0 1 ∧
    (actualBookCircleCut : Set Circle)={g | g≠1} ∧
    ∃ e : Diffeomorph IR IC actualBookOpenTurn actualBookCircleCut ∞,
      (∀ t, (e t:Circle)=Circle.exp (2*Real.pi*(t:ℝ))) ∧
      ∀ g, (e.symm g:ℝ)=(Complex.arg (-((g:Circle):ℂ))+Real.pi)/(2*Real.pi) := by
  exact ⟨rfl,rfl,actualBookOpenTurnDiffeomorphism,fun _ => rfl,fun _ => rfl⟩

/-- Genuine mixed coefficients and negative angular scale, not a
test with connection column zero. -/
theorem raw_nonhorizontal_negative_scale :
    (principalAngleBlockMatrix (!![(0:ℝ),2;-2,0] : Matrix (Fin 2) (Fin 2) ℝ)
      (fun _ => 5) (-3)).det=36 := by
  rw [principal_angle_block_det _ _ _ (by norm_num),Matrix.det_fin_two_of]
  norm_num

variable {G F H Z B ι : Type*}
  [Group G] [TopologicalSpace G] [T2Space G] [ChartedSpace ℝ G]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
  [TopologicalSpace Z] [ChartedSpace F Z]
  [TopologicalSpace B] [ChartedSpace H B]
local notation "IZ" => 𝓘(ℝ,F)
local notation "IB" => 𝓘(ℝ,H)
local notation "IP" => ModelWithCorners.prod IB IR

/-- Start from the actual principal bundle and period marking:
neither a supplied local chart nor a supplied angle vector is
present in this entry point. -/
theorem raw_actual_principal_chart_and_angular_jet
    (φ : SmoothAction ℝ G F Z) (π : Z→B) (hπ : IsPrincipalBundle (F:=H) φ π)
    (j : ActualBookCircleMarking G) (x : B) :
    ∃ (U : Opens B) (V : Opens Z) (s : U→Z)
      (d : Diffeomorph IP IZ (U×actualBookOpenTurn) V ∞),
      x∈U ∧ (∀ (z : Z) (hz : π z∈U), z∉V ↔ z=s ⟨π z,hz⟩) ∧
      (∀ q : U×actualBookOpenTurn, (d q:Z)=φ.action (j.exp (q.2:ℝ)) (s q.1)) ∧
      ∀ q : U×actualBookOpenTurn,
        let L : (H×ℝ)→L[ℝ] F := mfderiv IP IZ (fun t => (d t:Z)) q
        let D : F→L[ℝ] H := mfderiv IZ IB π (d q:Z)
        D.comp L=ContinuousLinearMap.fst ℝ H ℝ ∧
          L (0,1)=j.scale • (show F from φ.fundamental (1:ℝ) (d q:Z)) := by
  obtain ⟨U,V,s,d,hx,_,_,hA,hP,hS⟩ := actual_native_principal_open_turn φ π hπ j x
  exact ⟨U,V,s,d,hx,hS,hA,actual_principal_open_turn_native_jet φ π hπ j s d hA hP⟩

/-- Pull back the actual signed curvature model, not a supplied
block matrix; the square-root coefficient follows on every
retained clock value and every original principal patch. -/
theorem raw_actual_marked_principal_liouville_coefficient [IsManifold IZ ∞ Z] [FiniteDimensional ℝ F]
    [IsManifold IR ∞ G] [Fintype ι] [DecidableEq ι] (c : ℝ)
    (φ : SmoothAction ℝ G F Z) (π : Z→B) (hπ : IsPrincipalBundle (F:=H) φ π)
    (j : ActualBookCircleMarking G) (x : B)
    (omega β : Form H B 2) (α : Form F Z 1) (hα : α.IsSmooth)
    (hβ : (Form.pullback π β : Form F Z 2)=Form.exteriorDerivative α)
    (hNorm : ∀ z, Form.eval₁ α z (φ.fundamental (1:ℝ) z)=1)
    (b : ι→H) :
    ∃ (U : Opens B) (V : Opens Z) (s : U→Z)
      (d : Diffeomorph IP IZ (U×actualBookOpenTurn) V ∞),
      x∈U ∧ (∀ (z : Z) (hz : π z∈U), z∉V ↔ z=s ⟨π z,hz⟩) ∧
      ∀ p : (U×actualBookOpenTurn)×nativeMomentInterval c,
        let f : (U×actualBookOpenTurn)×nativeMomentInterval c→Z×nativeMomentInterval c :=
          fun q => (d q.1,q.2)
        let sigma : Form ((H×ℝ)×ℝ) ((U×actualBookOpenTurn)×nativeMomentInterval c) 2 :=
          Form.pullback f (actualNativeCouplingForm (Form.pullback π omega) α)
        let A : Matrix ι ι ℝ := fun i k =>
          Form.eval₂ (omega-(p.2:ℝ) • β) (p.1.1:B) (b i) (b k)
        let K : Matrix (ι⊕Fin 2) (ι⊕Fin 2) ℝ := fun i k =>
          Form.eval₂ sigma p (principalAngleFrame b i) (principalAngleFrame b k)
        Real.sqrt K.det = |j.scale| * Real.sqrt A.det := by
  obtain ⟨U,V,s,d,hx,_,_,hA,hP,hS⟩ := actual_native_principal_open_turn φ π hπ j x
  exact ⟨U,V,s,d,hx,hS,fun p =>
    actual_principal_coupling_chart_sqrt_det φ π hπ j s d hA hP omega β α hα hβ hNorm p b⟩

#print axioms raw_original_book_open_turn
#print axioms raw_nonhorizontal_negative_scale
#print axioms raw_actual_principal_chart_and_angular_jet
#print axioms raw_actual_marked_principal_liouville_coefficient
end CannasHarness.Smooth.Ch30BookCircle.RawAudit
