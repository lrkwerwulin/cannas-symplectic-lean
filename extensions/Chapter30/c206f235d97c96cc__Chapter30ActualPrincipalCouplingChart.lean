import CannasHarness.Chapter30ActualPrincipalOpenTurnJet
import CannasHarness.Chapter30ActualCircleCouplingReductionSlice

/-! Pull the genuine coupling form back to the actual principal
open-turn chart times the moment window. No horizontal chart
or prescribed chart derivative is assumed. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 20000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Topology Manifold TopologicalSpace
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30BookCircle
open Ch30ActualCircleCoupling Ch16LocalExteriorCalculus

variable {G F H Z B : Type*}
  [Group G] [TopologicalSpace G] [ChartedSpace ℝ G]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
  [TopologicalSpace Z] [ChartedSpace F Z] [IsManifold 𝓘(ℝ,F) ∞ Z]
  [TopologicalSpace B] [ChartedSpace H B]
local notation "IZ" => 𝓘(ℝ,F)
local notation "IB" => 𝓘(ℝ,H)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IP" => ModelWithCorners.prod IB IR
local notation "IS" => ModelWithCorners.prod IP IR
local notation "IT" => ModelWithCorners.prod IZ IR
local notation "HS" => 𝓘(ℝ,(H×ℝ)×ℝ)
local notation "FT" => 𝓘(ℝ,F×ℝ)
variable {c : ℝ} {U : Opens B} {V : Opens Z}
local notation "X" => U×actualBookOpenTurn
local notation "J" => nativeMomentInterval c

scoped instance (priority := 10) actualBookTurnChartedSpace :
    ChartedSpace (H×ℝ) X := prodChartedSpace H U ℝ actualBookOpenTurn

scoped instance (priority := 10) actualBookTurnClockChartedSpace :
    ChartedSpace ((H×ℝ)×ℝ) (X×J) := prodChartedSpace (H×ℝ) X ℝ J

scoped instance (priority := 10) actualBookNativeClockChartedSpace :
    ChartedSpace (F×ℝ) (Z×J) := prodChartedSpace F Z ℝ J

/-- The unmodified genuine chart on the actual open band, with
no change to the underlying level form or moment clock. -/
def actualPrincipalOpenTurnBand (d : Diffeomorph IP IZ X V ∞) :
    Diffeomorph IS IT (X×J) (V×J) ∞ :=
  d.prodCongr (Diffeomorph.refl IR J ∞)

omit [IsManifold IZ ∞ Z] in
/-- The tangent lift into the full band is the differentiated
product of the verified chart and the actual moment clock. -/
theorem actual_principal_open_turn_band_jet (d : Diffeomorph IP IZ X V ∞) (p : X×J)
    (u : (H×ℝ)×ℝ) :
    let f : X×J→Z×J := fun q => (d q.1,q.2)
    let L : (H×ℝ)→L[ℝ] F := mfderiv IP IZ (fun q => (d q:Z)) p.1
    (show ((H×ℝ)×ℝ)→L[ℝ] (F×ℝ) from mfderiv HS FT f p) u=(L u.1,u.2) := by
  let g : X→Z := fun q => (d q:Z)
  let f : X×J→Z×J := fun q => (g q.1,q.2)
  let L : (H×ℝ)→L[ℝ] F := mfderiv IP IZ g p.1
  change (show ((H×ℝ)×ℝ)→L[ℝ] (F×ℝ) from mfderiv HS FT f p) u=(L u.1,u.2)
  have hS : IS=HS := by simp only [modelWithCornersSelf_prod]
  have hT : IT=FT := modelWithCornersSelf_prod.symm
  rw [←hS,←hT]
  have hd : MDifferentiableAt IP IZ g p.1 :=
    (contMDiff_subtype_val.comp d.contMDiff).mdifferentiableAt (by simp)
  let P : X×J→X := Prod.fst
  let Q : X×J→J := Prod.snd
  have hp : MDifferentiableAt IS IP P p := mdifferentiableAt_fst
  have hq : MDifferentiableAt IS IR Q p := mdifferentiableAt_snd
  let R : ((H×ℝ)×ℝ)→L[ℝ] (H×ℝ) := mfderiv IS IP P p
  let L₁ : ((H×ℝ)×ℝ)→L[ℝ] F := mfderiv IS IZ (g∘P) p
  let L₂ : ((H×ℝ)×ℝ)→L[ℝ] ℝ := mfderiv IS IR Q p
  let T : ((H×ℝ)×ℝ)→L[ℝ] (F×ℝ) := mfderiv IS IT f p
  have hR : R=ContinuousLinearMap.fst ℝ (H×ℝ) ℝ := mfderiv_fst
  have h₁ : L₁=L.comp R := mfderiv_comp p hd hp
  have h₂ : L₂=ContinuousLinearMap.snd ℝ (H×ℝ) ℝ := mfderiv_snd
  have hBoth : T=L₁.prod L₂ := mfderiv_prodMk (hd.comp p hp) hq
  change T u=_
  rw [hBoth,h₁,hR,h₂]
  rfl

/-- Exact tensor evaluated on arbitrary original chart tangents.
Mixed terms are retained, with true derivative of the local
section; no assumption that those terms vanish. -/
theorem actual_principal_open_turn_coupling_eval [FiniteDimensional ℝ F]
    (φ : SmoothAction ℝ G F Z) (π : Z→B) (hπ : IsPrincipalBundle (F:=H) φ π)
    (j : ActualBookCircleMarking G) (s : U→Z) (d : Diffeomorph IP IZ X V ∞)
    (hA : ∀ q : X, (d q:Z)=φ.action (j.exp (q.2:ℝ)) (s q.1))
    (hP : ∀ q : X, π (d q:Z)=(q.1:B))
    (omega β : Form H B 2) (α : Form F Z 1) (hα : α.IsSmooth)
    (hβ : (Form.pullback π β : Form F Z 2)=Form.exteriorDerivative α)
    (p : X×J) (u v : (H×ℝ)×ℝ) :
    let f : X×J→Z×J := fun q => (d q.1,q.2)
    let L : (H×ℝ)→L[ℝ] F := mfderiv IP IZ (fun q => (d q:Z)) p.1
    Form.eval₂ (Form.pullback f (actualNativeCouplingForm (Form.pullback π omega) α) :
      Form ((H×ℝ)×ℝ) (X×J) 2) p u v=
      Form.eval₂ (omega-(p.2:ℝ) • β) (p.1.1:B) u.1.1 v.1.1+
        Form.eval₁ α (d p.1:Z) (L u.1)*v.2-u.2*Form.eval₁ α (d p.1:Z) (L v.1) := by
  let f : X×J→Z×J := fun q => (d q.1,q.2)
  let L : (H×ℝ)→L[ℝ] F := mfderiv IP IZ (fun q => (d q:Z)) p.1
  let D : F→L[ℝ] H := mfderiv IZ IB π (d p.1:Z)
  have hJ : D.comp L=ContinuousLinearMap.fst ℝ H ℝ :=
    (actual_principal_open_turn_native_jet φ π hπ j s d hA hP p.1).1
  have hD (w : H×ℝ) : D (L w)=w.1 := congrArg (fun A : (H×ℝ)→L[ℝ] H => A w) hJ
  let sigma := actualNativeCouplingForm (δ:=c) (Form.pullback π omega) α
  change Form.eval₂ (Form.pullback f sigma : Form ((H×ℝ)×ℝ) (X×J) 2) p u v=_
  rw [actual_native_form_eval₂_pullback,
    actual_principal_open_turn_band_jet d p u,actual_principal_open_turn_band_jet d p v,
    actual_native_coupling_form_eval _ α hα]
  change Form.eval₂ (Form.pullback π omega : Form F Z 2) (d p.1:Z) (L u.1) (L v.1)-
      (p.2:ℝ)*Form.eval₂ (Form.exteriorDerivative α) (d p.1:Z) (L u.1) (L v.1)+
        Form.eval₁ α (d p.1:Z) (L u.1)*v.2-u.2*Form.eval₁ α (d p.1:Z) (L v.1)=_
  have hB : Form.eval₂ (Form.pullback π omega : Form F Z 2) (d p.1:Z) (L u.1) (L v.1)-
      (p.2:ℝ)*Form.eval₂ (Form.exteriorDerivative α) (d p.1:Z) (L u.1) (L v.1)=
      Form.eval₂ (omega-(p.2:ℝ) • β) (p.1.1:B) u.1.1 v.1.1 := by
    calc
      _ = Form.eval₂ (Form.pullback π omega-(p.2:ℝ) • Form.exteriorDerivative α : Form F Z 2)
          (d p.1:Z) (L u.1) (L v.1) := rfl
      _ = Form.eval₂ (Form.pullback π (omega-(p.2:ℝ) • β) : Form F Z 2)
          (d p.1:Z) (L u.1) (L v.1) := by
        rw [actual_circle_affine_reduced_pullback omega β α (p.2:ℝ) hβ]
      _ = _ := by
        rw [actual_native_form_eval₂_pullback,hP]
        change Form.eval₂ (omega-(p.2:ℝ) • β) (p.1.1:B) (D (L u.1)) (D (L v.1))=_
        rw [hD,hD]
  rw [hB]

#print axioms actualPrincipalOpenTurnBand
#print axioms actual_principal_open_turn_band_jet
#print axioms actual_principal_open_turn_coupling_eval
end CannasHarness.Smooth.Ch30BookCircle
