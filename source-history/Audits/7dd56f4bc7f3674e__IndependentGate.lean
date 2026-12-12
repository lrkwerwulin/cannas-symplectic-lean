import CannasHarness.Chapter30ActualNativeArbitraryReductionChern
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 6100000
noncomputable section
open Set Filter Function Topology Manifold
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30NativeChern.RawArbitraryReduction
open Ch30BookCircle
universe u v

section Native
variable {E M F Z : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace Z] [ChartedSpace F Z] [IsManifold 𝓘(ℝ,F) ∞ Z]
local notation "IE" => 𝓘(ℝ,E)
local notation "IF" => 𝓘(ℝ,F)

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem raw_scaled_physical_level_compact
    (μ : M→ℝ) (h : IsProperMap μ) (k r : ℝ) (hk : k≠0)
    (S : ClosedSubmanifold F Z E M)
    (hS : range S.inclusion=(fun x => k*μ x) ⁻¹' {r}) :
    CompactSpace Z := book_native_scaled_proper_level_compact μ h k r hk S hS

omit [FiniteDimensional ℝ E] in
theorem raw_actual_de_rham_exact_representative (f : Z→M) (hf : ContMDiff IF IE ∞ f)
    (η : Form E M 1) (hη : η.IsSmooth) :
    (Form.pullback f (Form.exteriorDerivative η) : Form F Z 2)=
      Form.exteriorDerivative (Form.pullback f η : Form F Z 1) :=
  congrArg Subtype.val (book_native_smooth_pullback_exterior f hf 1 ⟨η,hη⟩)

theorem raw_actual_de_rham_inverse_composite (f : Diffeomorph IF IE Z M ∞)
    (a : BookNativeOrdinaryH2 (E:=E) (B:=M)) :
    bookNativeOrdinaryH2Pullback f.symm f.symm.contMDiff (bookNativeOrdinaryH2Pullback f f.contMDiff a)=a :=
  book_native_h2_diffeomorph_pullback_inverse f a
end Native

variable {G E F H K L M Z Y : Type*} {B : Type u} {Q : Type v}
  [TopologicalSpace G] [Group G] [ChartedSpace ℝ G] [IsManifold 𝓘(ℝ,ℝ) ∞ G]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace Z] [ChartedSpace F Z] [IsManifold 𝓘(ℝ,F) ∞ Z]
  [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]
  [TopologicalSpace B] [ChartedSpace H B] [IsManifold 𝓘(ℝ,H) ∞ B] [T2Space B]
  [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K]
  [TopologicalSpace Y] [ChartedSpace K Y] [IsManifold 𝓘(ℝ,K) ∞ Y]
  [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
  [TopologicalSpace Q] [ChartedSpace L Q] [IsManifold 𝓘(ℝ,L) ∞ Q]
local notation "IE" => 𝓘(ℝ,E)
local notation "IF" => 𝓘(ℝ,F)
local notation "IB" => 𝓘(ℝ,H)
local notation "IY" => 𝓘(ℝ,K)
local notation "IQ" => 𝓘(ℝ,L)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IC" => 𝓘(ℝ,StockCircleModel)

/-- Both principal atlases come from their own original smooth local
trivialization input. No compactness of the alternative level,
shared model space, quotient comparison, curvature or class equality
is given. Compare literal ambient inclusions and both class directions. -/
theorem raw_original_period_one_arbitrary_quotient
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
    (hInv : ∀ g z (a : F),Form.eval₁ α (φ.action g z)
      ((show F→L[ℝ]F from mfderiv IF IF (φ.action g) z) a)=Form.eval₁ α z a)
    (c : ℝ) (d : BookNativeRawMomentBand (E:=E) (F:=F) μ hμ.continuous c S₀.inclusion)
    (hTensor : d.SignedTensor w.form (Form.pullback S₀.inclusion w.form) α)
    (hEquiv : ∀ g (p : Z×BookNativeMomentClock c),d.map (φ.action g p.1,p.2)=ψ.action g (d.map p))
    (j : Diffeomorph IC IR Circle G ∞) (hMul : ∀ a b,j (a*b)=j a*j b)
    (r : ℝ) (hr : |r| < |bookNativeMarkGain j| * c)
    (T : ClosedSubmanifold K Y E M) (χ : SmoothAction ℝ G K Y) (q : Y→Q)
    (wT : SymplecticForm L Q)
    (hRT : range T.inclusion=(fun x => bookNativeMarkGain j*μ x) ⁻¹' {r})
    (hET : ∀ g y,T.inclusion (χ.action g y)=ψ.action g (T.inclusion y))
    (hq : ContMDiff IY IQ ∞ q) (hFreeT : χ.IsFree)
    (hFiberT : ∀ y,q ⁻¹' {q y}=χ.orbit y)
    (hTrivT : BookNativeRawLocalPrincipalTrivializations (H:=L) q χ)
    (hRedT : (Form.pullback T.inclusion w.form : Form K Y 2)=Form.pullback q wT.form) :
    let P := bookNativeOriginalPrincipalAtlasFromTrivializations (H:=H) π φ hπ hFree hFiber hTriv
    letI : CompactSpace Z := d.initial_compact S₀ hProper
    letI : CompactSpace B := P.base_compact
    let C := bookNativeIntegralCechComparison (E:=H) (P.markedAtlas j hMul).chern
    ∃ (β : Form H B 2) (hβs : β.IsSmooth) (hβc : β.IsClosed)
      (S : ClosedSubmanifold F Z E M) (e : Diffeomorph IF IY Z Y ∞) (f : Diffeomorph IB IQ B Q ∞),
      C=bookNativeNegativeCurvatureClass β hβs hβc ∧
      range S.inclusion=(fun x => bookNativeMarkGain j*μ x) ⁻¹' {r} ∧
      (∀ z,T.inclusion (e z)=S.inclusion z) ∧
      (∀ z,f (π z)=q (e z)) ∧
      (Form.pullback f wT.form : Form H B 2)=ω₀.form-r • β ∧
      (Form.pullback f.symm (ω₀.form-r • β) : Form L Q 2)=wT.form ∧
      bookNativeOrdinaryH2Pullback f f.contMDiff
          (bookNativeOrdinaryH2Class (bookNativeClosedTwoFromForm wT.form wT.isSymplectic.1 wT.isSymplectic.2.1))=
        bookNativeOrdinaryH2Class (bookNativeClosedTwoFromForm ω₀.form ω₀.isSymplectic.1 ω₀.isSymplectic.2.1)+r • C ∧
      bookNativeOrdinaryH2Class (bookNativeClosedTwoFromForm wT.form wT.isSymplectic.1 wT.isSymplectic.2.1)=
        bookNativeOrdinaryH2Pullback f.symm f.symm.contMDiff
          (bookNativeOrdinaryH2Class (bookNativeClosedTwoFromForm ω₀.form ω₀.isSymplectic.1 ω₀.isSymplectic.2.1))+
          r • bookNativeOrdinaryH2Pullback f.symm f.symm.contMDiff C := by
  let P := bookNativeOriginalPrincipalAtlasFromTrivializations (H:=H) π φ hπ hFree hFiber hTriv
  obtain ⟨β,hβs,hβc,_,hChern,hBand⟩ :=
    book_native_original_proper_circle_raw_band_chern_all_quotients (K:=K) (L:=L) (Y:=Y) (Q:=Q)
      ψ φ μ hμ hProper S₀ π P w ω₀ hRed₀ α hα hNorm hInv c d hTensor hEquiv j hMul
  obtain ⟨S,_,hR,_,_,_,_,_,_,hComparison⟩ := hBand r hr
  obtain ⟨e,f,he,_,_,hf,_,hP,hPi,hClass,hClassInv⟩ := hComparison T χ q wT hRT hET hq
    hFreeT hFiberT hTrivT hRedT
  exact ⟨β,hβs,hβc,S,e,f,hChern,hR,he,hf,hP,hPi,hClass,hClassInv⟩

#print axioms raw_scaled_physical_level_compact
#print axioms raw_actual_de_rham_exact_representative
#print axioms raw_actual_de_rham_inverse_composite
#print axioms raw_original_period_one_arbitrary_quotient
end CannasHarness.Smooth.Ch30NativeChern.RawArbitraryReduction
