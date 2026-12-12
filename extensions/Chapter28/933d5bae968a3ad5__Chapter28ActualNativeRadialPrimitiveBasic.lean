import CannasHarness.Chapter28ActualNativeRadialPrimitiveIntegral
import CannasHarness.Chapter28ActualRadialHomotopyEquivarianceJets

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 9000000
noncomputable section
open Set Filter Function MeasureTheory
open scoped Manifold ContDiff Interval Topology
namespace CannasHarness.Chapter28ActualNativeRadialPrimitiveBasic
open CannasHarness.Smooth
open CannasHarness.Chapter28ActualConvexRadialTwoFormData
open CannasHarness.Chapter28ActualRadialHomotopyProjectionJets
open CannasHarness.Chapter28ActualRadialHomotopyEquivarianceJets
open CannasHarness.Chapter28ActualNativeRadialPrimitiveIntegral

variable {G D E M:Type}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace D G]
  [TopologicalSpace M] [ChartedSpace E M]
local notation "Iₘ" => 𝓘(ℝ,E)
local notation "I𝕥" => (ModelWithCorners.prod 𝓘(ℝ,ℝ) Iₘ)
local notation "I" => Icc (0:ℝ) 1

/-- Actual original radial transport preserves basicness over
the entire full group. Both the angular and slice contributions
are covered by differentiation of the same original equivariance. -/
theorem actualRadialPhysicalPrimitive_basic
    (ψ:SmoothAction D G E M) (O:Set M)
    (R:ℝ×M→M) (T:Set (ℝ×M)) (hT:IsOpen T) (hR:ContMDiffOn I𝕥 Iₘ ∞ R T)
    (hStrip:∀s∈I,∀p∈O,(s,p)∈T)
    (hEq:∀z∈T,∀g:G,(z.1,ψ.action g z.2)∈T ∧ R (z.1,ψ.action g z.2)=ψ.action g (R z))
    (hInvO:∀g:G,∀p∈O,ψ.action g p∈O) (hRO:∀z∈T,R z∈O)
    (Δ:Form E M 2) (a:Form E M 1)
    (hA:∀p∈O,∀u:E,Form.eval₁ a p u=∫s : ℝ in 0..1,actualNativeRadialPhysicalIntegrand R Δ p u s)
    (hHor:∀p∈O,∀v:D,∀u:E,Form.eval₂ Δ p (ψ.fundamental v p) u=0)
    (hInv:∀g:G,∀p∈O,∀u v:E,let A : E→L[ℝ]E := mfderiv Iₘ Iₘ (ψ.action g) p
      Form.eval₂ Δ (ψ.action g p) (A u) (A v)=Form.eval₂ Δ p u v) :
    (∀g:G,∀p∈O,Form.pullback (ψ.action g) a p=a p) ∧
      ∀p∈O,∀v:D,Form.eval₁ a p (ψ.fundamental v p)=0 := by
  constructor
  · intro g p hp
    let Dg : E→L[ℝ]E := mfderiv Iₘ Iₘ (ψ.action g) p
    have hInv₁ (u:E) : Form.eval₁ a (ψ.action g p) (Dg u)=Form.eval₁ a p u := by
      rw [hA _ (hInvO g p hp),hA p hp]
      apply intervalIntegral.integral_congr
      intro s hs
      have hs' : s∈I := by simpa only [uIcc_of_le zero_le_one] using hs
      have hP := hStrip s hs' p hp
      let z := R (s,p)
      let z' := R (s,ψ.action g p)
      let A : E→L[ℝ]E := mfderiv Iₘ Iₘ (ψ.action g) z
      have hZ : z'=ψ.action g z := (hEq (s,p) hP g).2
      have hJ := actualRadialHomotopy_equivariantJets ψ R T hT hR hEq s p hP g
      change Form.eval₂ Δ z' (actualRadialTimeVelocity (E:=E) R s (ψ.action g p))
        (actualRadialSpatialJet (E:=E) R s (ψ.action g p) (Dg u))=
        Form.eval₂ Δ z (actualRadialTimeVelocity (E:=E) R s p) (actualRadialSpatialJet (E:=E) R s p u)
      let eval := fun q:M↦fun w:E×E↦Form.eval₂ Δ q w.1 w.2
      have hPair := congrArg₂ Prod.mk hJ.1 (hJ.2 u)
      exact (congrArg₂ eval hZ hPair).trans
        (hInv g z (hRO (s,p) hP) (actualRadialTimeVelocity (E:=E) R s p) (actualRadialSpatialJet (E:=E) R s p u))
    apply ContinuousAlternatingMap.ext
    intro w
    have hw : w=![w 0] := by funext i; fin_cases i; rfl
    rw [hw]
    let u := w 0
    let a' : E [⋀^Fin 1]→L[ℝ]ℝ := a (ψ.action g p)
    change a' (Dg ∘ ![u])=(a p) ![u]
    have hv : Dg ∘ ![u]=![Dg u] := by funext i; fin_cases i; rfl
    exact (congrArg a' hv).trans (hInv₁ u)
  · intro p hp v
    rw [hA p hp]
    have hZero : (∫s : ℝ in 0..1,actualNativeRadialPhysicalIntegrand R Δ p (ψ.fundamental v p) s)=
        ∫s : ℝ in 0..1,(0:ℝ) := by
      apply intervalIntegral.integral_congr
      intro s hs
      have hs' : s∈I := by simpa only [uIcc_of_le zero_le_one] using hs
      have hP := hStrip s hs' p hp
      let z := R (s,p)
      let u := actualRadialTimeVelocity (E:=E) R s p
      let w := ψ.fundamental v z
      have hf := actualRadialHomotopy_fundamental ψ R T hT hR hEq s p hP v
      change Form.eval₂ Δ z u (actualRadialSpatialJet (E:=E) R s p (ψ.fundamental v p))=0
      change actualRadialSpatialJet (E:=E) R s p (ψ.fundamental v p)=w at hf
      have hz : Form.eval₂ Δ z w u=0 := hHor z (hRO (s,p) hP) v u
      let η : E [⋀^Fin 2]→L[ℝ]ℝ := Δ z
      exact (congrArg (Form.eval₂ Δ z u) hf).trans
        ((actualRadialTwoForm_swap η w u).trans ((congrArg Neg.neg hz).trans (neg_zero)))
    rw [hZero,intervalIntegral.integral_zero]

end CannasHarness.Chapter28ActualNativeRadialPrimitiveBasic
