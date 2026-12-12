import CannasHarness.Chapter30ActualNativeArbitraryTubeIndependence
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 6200000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Filter Topology TopologicalSpace Manifold
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30NativeChern.RawTwoBand
universe u v

section Total
variable {E F M Z : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace Z] [ChartedSpace F Z]
  {μ : M→ℝ} {hμ : Continuous μ} {i : Z→M} {a b c : ℝ}
local notation "Band" => BookNativeRawMomentBand (E:=E) (F:=F) μ hμ

theorem raw_literal_reverse_band_clock_and_inverse (A : Band a i) (D : Band b i)
    (ha : c≤a) (hb : c≤b) (z : Z) (t : BookNativeMomentClock c) :
    (D.tube.symm (bookNativeBandToOtherTarget A ha hb (z,t))).2.val=t.val ∧
    (D.tube ((bookNativeBandTransition A D ha hb (z,t)),bookNativeClockWiden hb t):M)=
      (A.tube (z,bookNativeClockWiden ha t):M) ∧
    bookNativeBandTransition D A hb ha (bookNativeBandTransition A D ha hb (z,t),t)=z :=
  ⟨congrArg Subtype.val (book_native_band_transition_clock A D ha hb (z,t)),
    book_native_band_transition_slice A D ha hb (z,t),
    book_native_band_transition_inverse A D ha hb (z,t)⟩
end Total

section Base
variable {H B : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]
  [TopologicalSpace B] [ChartedSpace H B] [IsManifold 𝓘(ℝ,H) ∞ B]
local notation "IB" => 𝓘(ℝ,H)
local notation "IR" => 𝓘(ℝ,ℝ)

theorem raw_base_path_absolute_time_identity_cohomology {c : ℝ} {hc : 0<c}
    (P : BookNativeBandQuotientFamily (H:=H) B c hc)
    (t : BookNativeMomentClock c) (x : BookNativeOrdinaryH2 (E:=H) (B:=B)) :
    ∃ I : Isotopy H B, (∀ q,I.atTime 0 q=q) ∧ I.atTime 1=P.atClock t ∧
      ContMDiff (ModelWithCorners.prod IB IR) IB ∞ (fun p : B×ℝ => (I.atTime p.2).symm p.1) ∧
      bookNativeOrdinaryH2Pullback (I.atTime 1) (I.atTime 1).contMDiff x=x := by
  refine ⟨P.isotopy t,(P.isotopy t).starts,P.isotopy_end t,P.isotopy_inverse_smooth t,?_⟩
  rw [P.isotopy_end]
  exact P.h2_pullback_eq_self t x
end Base

variable {G E F H K L M Z Y : Type*} {B : Type u} {Q : Type v}
  [Group G] [TopologicalSpace G] [ChartedSpace ℝ G]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace Z] [ChartedSpace F Z] [IsManifold 𝓘(ℝ,F) ∞ Z]
  [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]
  [TopologicalSpace B] [ChartedSpace H B] [IsManifold 𝓘(ℝ,H) ∞ B]
  [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K]
  [TopologicalSpace Y] [ChartedSpace K Y] [IsManifold 𝓘(ℝ,K) ∞ Y]
  [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
  [TopologicalSpace Q] [ChartedSpace L Q] [IsManifold 𝓘(ℝ,L) ∞ Q]
local notation "IF" => 𝓘(ℝ,F)
local notation "IB" => 𝓘(ℝ,H)
local notation "IY" => 𝓘(ℝ,K)
local notation "IQ" => 𝓘(ℝ,L)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "Clock" => BookNativeMomentClock

/-- Independent RAW from both literal original charts and both
original geometric tube choices: exactness of the difference on
actual smooth closed representatives as well as a true native
diffeomorphism at every time, not merely equal symbols for classes. -/
theorem raw_original_two_band_smooth_isotopy_and_actual_exact_difference
    (μ : M→ℝ) (hμ : Continuous μ) (hP : IsProperMap μ)
    (S₀ : ClosedSubmanifold F Z E M) (ψ : SmoothAction ℝ G E M)
    (φ : SmoothAction ℝ G F Z) (π : Z→B)
    (hπ : ContMDiff IF IB ∞ π) (hFree : φ.IsFree)
    (hFiber : ∀ z,π ⁻¹' {π z}=φ.orbit z)
    (hTriv : BookNativeRawLocalPrincipalTrivializations (H:=H) π φ)
    (a b : ℝ)
    (A : BookNativeRawMomentBand (E:=E) (F:=F) μ hμ a S₀.inclusion)
    (D : BookNativeRawMomentBand (E:=E) (F:=F) μ hμ b S₀.inclusion)
    (hA : ∀ g (p : Z×Clock a),A.map (φ.action g p.1,p.2)=ψ.action g (A.map p))
    (hD : ∀ g (p : Z×Clock b),D.map (φ.action g p.1,p.2)=ψ.action g (D.map p))
    (r : ℝ) (hr : |r| < min a b)
    (T : ClosedSubmanifold K Y E M) (χ : SmoothAction ℝ G K Y) (q : Y→Q)
    (hT : range T.inclusion=μ ⁻¹' {r})
    (hE : ∀ g y,T.inclusion (χ.action g y)=ψ.action g (T.inclusion y))
    (hq : ContMDiff IY IQ ∞ q) (hFreeT : χ.IsFree)
    (hFiberT : ∀ y,q ⁻¹' {q y}=χ.orbit y)
    (hTrivT : BookNativeRawLocalPrincipalTrivializations (H:=L) q χ)
    (η : Form L Q 2) (hη : η.IsSmooth) (hC : η.IsClosed) :
    ∃ (uA uD : Diffeomorph IF IY Z Y ∞) (fA fD : Diffeomorph IB IQ B Q ∞)
      (R : ℝ→Diffeomorph IB IQ B Q ∞) (θ : Form H B 1),
      (∀ z,T.inclusion (uA z)=A.slice ⟨r,abs_lt.mp (hr.trans_le (min_le_left a b))⟩ z) ∧
      (∀ z,T.inclusion (uD z)=D.slice ⟨r,abs_lt.mp (hr.trans_le (min_le_right a b))⟩ z) ∧
      (∀ z,fA (π z)=q (uA z)) ∧ (∀ z,fD (π z)=q (uD z)) ∧
      R 0=fD ∧ R 1=fA ∧
      ContMDiff (ModelWithCorners.prod IB IR) IQ ∞ (fun p : B×ℝ => R p.2 p.1) ∧
      ContMDiff (ModelWithCorners.prod IQ IR) IB ∞ (fun p : Q×ℝ => (R p.2).symm p.1) ∧
      θ.IsSmooth ∧ (Form.pullback fA η : Form H B 2)-Form.pullback fD η=Form.exteriorDerivative θ := by
  let P := bookNativeOriginalPrincipalAtlasFromTrivializations π φ hπ hFree hFiber hTriv
  obtain ⟨uA,uD,fA,fD,R,heA,heD,hfA,hfD,h0,h1,hR,hInv,hClass,_⟩ :=
    book_native_original_proper_two_band_quotient_independence hP S₀ P ψ A D hA hD r hr
      T χ q hT hE hq hFreeT hFiberT hTrivT
  let C := bookNativeClosedTwoFromForm η hη hC
  have hc := hClass (bookNativeOrdinaryH2Class C)
  change bookNativeOrdinaryH2Pullback fA fA.contMDiff (bookNativeOrdinaryH2Class C)=
    bookNativeOrdinaryH2Pullback fD fD.contMDiff (bookNativeOrdinaryH2Class C) at hc
  simp only [book_native_h2_pullback_rep] at hc
  obtain ⟨θ,hθ,hdθ⟩ := (book_native_h2_eq_iff _ _).mp hc
  exact ⟨uA,uD,fA,fD,R,θ,heA,heD,hfA,hfD,h0,h1,hR,hInv,hθ,hdθ⟩

#print axioms raw_literal_reverse_band_clock_and_inverse
#print axioms raw_base_path_absolute_time_identity_cohomology
#print axioms raw_original_two_band_smooth_isotopy_and_actual_exact_difference
end CannasHarness.Smooth.Ch30NativeChern.RawTwoBand
