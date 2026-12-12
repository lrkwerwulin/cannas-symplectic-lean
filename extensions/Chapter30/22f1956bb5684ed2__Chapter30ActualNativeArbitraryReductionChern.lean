import CannasHarness.Chapter30ActualNativeOriginalPrincipalAtlas
import CannasHarness.Chapter30ActualNativeH2DiffeomorphPullback

/-! Original period-one affine Chern formula for arbitrary native
principal reductions of the same physical moment levels. The actual
raw coupling band remains the explicit upstream hypothesis; no
replay of the unavailable 30.6 flow closure is asserted here. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 6900000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Function Topology Manifold
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30NativeChern
open Ch30BookCircle
universe u v

section Class
variable {V X : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [TopologicalSpace X] [ChartedSpace V X] [IsManifold 𝓘(ℝ,V) ∞ X]
def bookNativeSymplecticH2 (w : SymplecticForm V X) : BookNativeOrdinaryH2 (E:=V) (B:=X) :=
  bookNativeOrdinaryH2Class (bookNativeClosedTwoFromForm w.form w.isSymplectic.1 w.isSymplectic.2.1)
end Class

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
local notation "Mark" => Diffeomorph IC IR Circle G ∞

/-- Every other genuine principal reduction of each original level
obtains actual commuting diffeomorphisms, exact tensor comparisons
in both directions and the actual affine class and its inverse
transport on ordinary real H². No compatibility of quotient charts
with the first quotient, or comparison of their classes, is assumed. -/
theorem book_native_original_proper_circle_raw_band_chern_all_quotients
    (ψ : SmoothAction ℝ G E M) (φ : SmoothAction ℝ G F Z)
    (μ : M→ℝ) (hμ : ContMDiff IE IR ∞ μ) (hProper : IsProperMap μ)
    (S₀ : ClosedSubmanifold F Z E M)
    (π : Z→B) (P : BookNativeRawRealPrincipalCharts (H:=H) π φ)
    (w : SymplecticForm E M) (ω₀ : SymplecticForm H B)
    (hZeroReduction : (Form.pullback S₀.inclusion w.form : Form F Z 2)=Form.pullback π ω₀.form)
    (α : Form F Z 1) (hα : α.IsSmooth)
    (hNorm : ∀ z,Form.eval₁ (E:=F) α z (bookNativeRealCircleOrbitJet (F:=F) φ z)=1)
    (hInv : ∀ g z (a : F),Form.eval₁ α (φ.action g z)
      ((show F→L[ℝ]F from mfderiv IF IF (φ.action g) z) a)=Form.eval₁ α z a)
    (c : ℝ) (d : BookNativeRawMomentBand (E:=E) (F:=F) μ hμ.continuous c S₀.inclusion)
    (hTensor : d.SignedTensor w.form (Form.pullback S₀.inclusion w.form) α)
    (hEquiv : ∀ g (p : Z×BookNativeMomentClock c),d.map (φ.action g p.1,p.2)=ψ.action g (d.map p))
    (j : Mark) (hMul : ∀ a b,j (a*b)=j a*j b) :
    letI : CompactSpace Z := d.initial_compact S₀ hProper
    letI : CompactSpace B := P.base_compact
    let A := P.markedAtlas j hMul
    let k := bookNativeMarkGain j
    let c₁ := bookNativeIntegralCechComparison (E:=H) A.chern
    ∃ (β : Form H B 2) (hβs : β.IsSmooth) (hβc : β.IsClosed),
      Form.exteriorDerivative α=Form.pullback π (k • β) ∧
      c₁=bookNativeNegativeCurvatureClass β hβs hβc ∧
      ∀ r : ℝ, |r| < |k| * c →
        ∃ (S : ClosedSubmanifold F Z E M) (v₀ : SymplecticForm H B),
          range S.inclusion=(fun x => k*μ x) ⁻¹' {r} ∧
          (∀ g z,S.inclusion (φ.action g z)=ψ.action g (S.inclusion z)) ∧
          (r=0 → ∀ z,S.inclusion z=S₀.inclusion z) ∧
          (∀ x∈range S.inclusion,Surjective (show E→L[ℝ]ℝ from mfderiv IE IR μ x)) ∧
          (Form.pullback S.inclusion w.form : Form F Z 2)=Form.pullback π v₀.form ∧
          v₀.form=ω₀.form-r • β ∧
          bookNativeSymplecticH2 v₀=bookNativeSymplecticH2 ω₀+r • c₁ ∧
          ∀ (T : ClosedSubmanifold K Y E M) (χ : SmoothAction ℝ G K Y) (q : Y→Q)
            (wT : SymplecticForm L Q), range T.inclusion=(fun x => k*μ x) ⁻¹' {r} →
            (∀ g y,T.inclusion (χ.action g y)=ψ.action g (T.inclusion y)) →
            ContMDiff IY IQ ∞ q → χ.IsFree → (∀ y,q ⁻¹' {q y}=χ.orbit y) →
            BookNativeRawLocalPrincipalTrivializations (H:=L) q χ →
            (Form.pullback T.inclusion w.form : Form K Y 2)=Form.pullback q wT.form →
            ∃ (e : Diffeomorph IF IY Z Y ∞) (f : Diffeomorph IB IQ B Q ∞),
              (∀ z,T.inclusion (e z)=S.inclusion z) ∧
              (∀ y,S.inclusion (e.symm y)=T.inclusion y) ∧
              (∀ g z,e (φ.action g z)=χ.action g (e z)) ∧
              (∀ z,f (π z)=q (e z)) ∧ (∀ y,f.symm (q y)=π (e.symm y)) ∧
              (Form.pullback f wT.form : Form H B 2)=ω₀.form-r • β ∧
              (Form.pullback f.symm (ω₀.form-r • β) : Form L Q 2)=wT.form ∧
              bookNativeOrdinaryH2Diffeomorph f (bookNativeSymplecticH2 wT)=
                bookNativeSymplecticH2 ω₀+r • c₁ ∧
              bookNativeSymplecticH2 wT=
                (bookNativeOrdinaryH2Diffeomorph f).symm (bookNativeSymplecticH2 ω₀) +
                r • (bookNativeOrdinaryH2Diffeomorph f).symm c₁ := by
  letI : CompactSpace Z := d.initial_compact S₀ hProper
  letI : CompactSpace B := P.base_compact
  let A := P.markedAtlas j hMul
  let k := bookNativeMarkGain j
  let c₁ := bookNativeIntegralCechComparison (E:=H) A.chern
  have hk : k≠0 := book_native_mark_gain_ne_zero j
  obtain ⟨β,hβs,hβc,hBasic,hChern,hBand⟩ := book_native_original_proper_circle_raw_band_chern
    ψ φ μ hμ hProper S₀ π P w ω₀ hZeroReduction α hα hNorm hInv c d hTensor hEquiv j hMul
  refine ⟨β,hβs,hβc,hBasic,hChern,?_⟩
  intro r hr
  obtain ⟨S,v₀,hR,hE,hZ,hReg,hRed,hAff,hClass⟩ := hBand r hr
  refine ⟨S,v₀,hR,hE,hZ,hReg,hRed,hAff,hClass,?_⟩
  intro T χ q wT hRT hET hq hFree hFiber hTriv hRedT
  letI : CompactSpace Y := book_native_scaled_proper_level_compact μ hProper k r hk T hRT
  let C := bookNativeOriginalPrincipalAtlasFromTrivializations q χ hq hFree hFiber hTriv
  obtain ⟨e,f,he,heInv,hEq,hf,hfInv,hF,hFInv⟩ :=
    book_native_coincident_level_reductions ψ φ χ S T (hR.trans hRT.symm)
      hE hET π q P C w.form v₀.form wT.form hRed hRedT
  have hi : (Form.pullback f.symm (ω₀.form-r • β) : Form L Q 2)=wT.form := by
    rw [←hAff]
    exact hFInv
  have hH : bookNativeOrdinaryH2Diffeomorph f (bookNativeSymplecticH2 wT)=
      bookNativeSymplecticH2 ω₀+r • c₁ :=
    (book_native_h2_diffeomorph_pullback_form f _ _ hF).trans hClass
  refine ⟨e,f,he,heInv,hEq,hf,hfInv,hF.trans hAff,hi,hH,?_⟩
  apply (bookNativeOrdinaryH2Diffeomorph f).injective
  rw [map_add,map_smul,LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply,hH]

#print axioms bookNativeSymplecticH2
#print axioms book_native_original_proper_circle_raw_band_chern_all_quotients
end CannasHarness.Smooth.Ch30NativeChern
