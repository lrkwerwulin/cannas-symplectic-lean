import CannasHarness.Chapter30ActualNativeOriginalPrincipalAtlas
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4700000
noncomputable section
open Set Filter Topology Manifold Function
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30NativeChern.RawOriginalBand
open Ch30BookCircle
universe u
variable {G E F H M Z : Type*} {B : Type u}
  [TopologicalSpace G] [Group G] [ChartedSpace ℝ G] [IsManifold 𝓘(ℝ,ℝ) ∞ G]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace Z] [ChartedSpace F Z] [IsManifold 𝓘(ℝ,F) ∞ Z]
  [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]
  [TopologicalSpace B] [ChartedSpace H B] [IsManifold 𝓘(ℝ,H) ∞ B] [T2Space B]
local notation "IE" => 𝓘(ℝ,E)
local notation "IF" => 𝓘(ℝ,F)
local notation "IB" => 𝓘(ℝ,H)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IC" => 𝓘(ℝ,StockCircleModel)
local notation "Mark" => Diffeomorph IC IR Circle G ∞

omit [IsManifold 𝓘(ℝ,ℝ) ∞ G] [FiniteDimensional ℝ F] [IsManifold 𝓘(ℝ,F) ∞ Z] in
theorem raw_original_stock_period_jet (j : Mark) (hMul : ∀ a b,j (a*b)=j a*j b)
    (φ : SmoothAction ℝ G F Z) (z : Z) :
    (show ℝ→L[ℝ]F from mfderiv IR IF
      (fun t : ℝ => φ.action (j (Circle.exp (2*Real.pi*t))) z) 0) 1=
      (show ℝ from mfderiv IC IR j (1:Circle) actualBookCircleGenerator) •
        ((show ℝ→L[ℝ]F from mfderiv IR IF (fun g : G => φ.action g z) (1:G)) 1) :=
  book_native_marked_real_orbit_jet j hMul φ z

/-- Actual physical level and sign. The input uses the
original local product trivialization witness and raw tube,
not the existence of a 30.7 reduction or a curvature class. -/
theorem raw_original_proper_band_literal_period_one_formula
    (ψ : SmoothAction ℝ G E M) (φ : SmoothAction ℝ G F Z)
    (μ : M→ℝ) (hμ : ContMDiff IE IR ∞ μ) (hProper : IsProperMap μ)
    (S₀ : ClosedSubmanifold F Z E M) (π : Z→B)
    (hπ : ContMDiff IF IB ∞ π) (hFree : φ.IsFree)
    (hFiber : ∀ z,π ⁻¹' {π z}=φ.orbit z)
    (hTriv : BookNativeRawLocalPrincipalTrivializations (H:=H) π φ)
    (w : SymplecticForm E M) (ω₀ : SymplecticForm H B)
    (hRed₀ : (Form.pullback S₀.inclusion w.form : Form F Z 2)=Form.pullback π ω₀.form)
    (α : Form F Z 1) (hα : α.IsSmooth)
    (hNorm : ∀ z : Z,Form.eval₁ (E:=F) α z
      ((show ℝ→L[ℝ]F from mfderiv IR IF (fun g : G => φ.action g z) (1:G)) 1)=1)
    (hInv : ∀ g z (v : F),Form.eval₁ α (φ.action g z)
      ((show F→L[ℝ]F from mfderiv IF IF (φ.action g) z) v)=Form.eval₁ α z v)
    (c : ℝ) (d : BookNativeRawMomentBand (E:=E) (F:=F) μ hμ.continuous c S₀.inclusion)
    (hTensor : d.SignedTensor w.form (Form.pullback S₀.inclusion w.form) α)
    (hEquiv : ∀ g (p : Z×BookNativeMomentClock c),d.map (φ.action g p.1,p.2)=ψ.action g (d.map p))
    (j : Mark) (hMul : ∀ a b,j (a*b)=j a*j b)
    (r : ℝ) (hr : |r| < |bookNativeMarkGain j| * c) :
    let P := bookNativeOriginalPrincipalAtlasFromTrivializations (H:=H) π φ hπ hFree hFiber hTriv
    letI : CompactSpace Z := d.initial_compact S₀ hProper
    letI : CompactSpace B := P.base_compact
    let A := P.markedAtlas j hMul
    ∃ (β : Form H B 2) (S : ClosedSubmanifold F Z E M) (v : SymplecticForm H B),
      range S.inclusion=(fun x => bookNativeMarkGain j*μ x) ⁻¹' {r} ∧
      (Form.pullback S.inclusion w.form : Form F Z 2)=Form.pullback π v.form ∧
      v.form=ω₀.form-r • β ∧
      bookNativeOrdinaryH2Class
        (bookNativeClosedTwoFromForm v.form v.isSymplectic.1 v.isSymplectic.2.1)=
      bookNativeOrdinaryH2Class
        (bookNativeClosedTwoFromForm ω₀.form ω₀.isSymplectic.1 ω₀.isSymplectic.2.1)+
        r • bookNativeIntegralCechComparison (E:=H) A.chern := by
  let P := bookNativeOriginalPrincipalAtlasFromTrivializations (H:=H) π φ hπ hFree hFiber hTriv
  obtain ⟨β,_,_,_,_,hLevels⟩ := book_native_original_proper_circle_raw_band_chern ψ φ μ hμ hProper
    S₀ π P w ω₀ hRed₀ α hα hNorm hInv c d hTensor hEquiv j hMul
  obtain ⟨S,v,hLevel,_,_,_,hRed,hAff,hClass⟩ := hLevels r hr
  exact ⟨β,S,v,hLevel,hRed,hAff,hClass⟩

#print axioms raw_original_stock_period_jet
#print axioms raw_original_proper_band_literal_period_one_formula
end CannasHarness.Smooth.Ch30NativeChern.RawOriginalBand
