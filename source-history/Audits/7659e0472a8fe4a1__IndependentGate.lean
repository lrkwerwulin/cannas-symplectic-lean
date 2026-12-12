import CannasHarness.Chapter30ActualBookTorusBandCurvature
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set Function Topology Manifold MeasureTheory
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30BookCircle.RawTorusCurvature
open CannasHarness.Chapter29StandardCircleProductManifold
open Ch16LocalExteriorCalculus

local notation "V" => EuclideanSpace ℝ (Fin 4)
local notation "J" => Fin 2
local notation "Y" => (J→ℝ)
local notation "BD" => CircleProductModel J
local notation "G" => (J→Circle)
local notation "TD" => (BD→L[ℝ]ℝ)
local notation "IV" => 𝓘(ℝ,V)
local notation "IY" => 𝓘(ℝ,Y)
local notation "K" => ActualNativeRegularLevelModel V Y
variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace V M] [IsManifold IV ∞ M]

/-- Every original native real direction has zero pairing in either
argument of the actual closed curvature, and the actual torus
preserves it. No given connection, local slice or quotient. -/
theorem raw_book_rank_two_actual_closed_horizontal_curvature :
    letI := standardCircleProductChartedSpace J
    ∀ (ψ : SmoothAction BD G V M) (w : SymplecticForm V M) (μ : M→TD) (hμ : IsMomentMap ψ w μ),
      ψ.IsSymplectic w → IsProperMap μ →
    let f : M→Y := actualBookTorusDualCoordinates ∘ μ
    let hf := (actual_original_book_torus_moment_coordinate_facts ψ w μ hμ).1
    let hInv := (actual_original_book_torus_moment_coordinate_facts ψ w μ hμ).2.1
    ∀ (a : Y) (ha : ∀ p : M, f p=a → Surjective (mfderiv IV IY f p)),
    let Z := ActualNativeRegularLevel f a
    let hZ : ∀ z : Z, Surjective (nativeRegularLevelDerivative (E:=V) f z) := fun z => ha z.1 z.2
    letI := actualNativeRegularLevelChartedSpace f hf a hZ
    let φ := actualNativeRegularLevel_originalAction f hf a hZ ψ hInv
    ∃ α : J→Form K Z 1,
      (∀ j, (Form.exteriorDerivative (α j)).IsClosed) ∧
      (∀ j z (X : BD), Form.eval₁ (α j) z (φ.fundamental X z)=actualBookTorusAxisEquiv.symm X j) ∧
      (∀ j (k : G), Form.pullback (E:=K) (φ.action k) (Form.exteriorDerivative (α j))=
        Form.exteriorDerivative (α j)) ∧
      ∀ j z (X : BD) (v : K),
        Form.eval₂ (Form.exteriorDerivative (α j)) z (φ.fundamental X z) v=0 ∧
        Form.eval₂ (Form.exteriorDerivative (α j)) z v (φ.fundamental X z)=0 := by
  letI := standardCircleProductChartedSpace J
  intro ψ w μ hμ hSymp hProper
  dsimp only
  intro a ha
  let f : M→Y := actualBookTorusDualCoordinates ∘ μ
  let hf := (actual_original_book_torus_moment_coordinate_facts ψ w μ hμ).1
  let Z := ActualNativeRegularLevel f a
  let hZ : ∀ z : Z, Surjective (nativeRegularLevelDerivative (E:=V) f z) := fun z => ha z.1 z.2
  letI := actualNativeRegularLevelChartedSpace f hf a hZ
  letI := actualNativeRegularLevel_isManifold f hf a hZ
  obtain ⟨_r,_hr,_e,α,_hM,_h0,_heq,_hS,_hCov,_hHam,_hMix,hSm,hN,_hInv,hCurv,hHor⟩ :=
    actual_proper_book_torus_connection_and_horizontal_curvature ψ w μ hμ hSymp hProper a ha
  exact ⟨α,fun j => exteriorDerivative_isClosed (α j) (hSm j),hN,hCurv,hHor⟩

#print axioms raw_book_rank_two_actual_closed_horizontal_curvature
end CannasHarness.Smooth.Ch30BookCircle.RawTorusCurvature
