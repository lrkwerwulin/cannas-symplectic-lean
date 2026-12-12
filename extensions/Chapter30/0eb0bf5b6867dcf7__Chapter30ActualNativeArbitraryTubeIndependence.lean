import CannasHarness.Chapter30ActualNativeBandH2Coherence
import CannasHarness.Chapter30ActualNativeOriginalPrincipalAtlas

/-! Cannas physical p.202, b004: the two identifications obtained
from TWO actual equivariant moment-band choices are isotopic.
They need not be literally equal. Compare genuine base and level
identifications, and their maps on ordinary real H². No claim
about arbitrary diffeomorphisms not arising from these bands. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6900000
noncomputable section
open Set Filter Function Topology TopologicalSpace Manifold
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30NativeChern
universe u v
variable {G E F H K L M Z Y : Type*} {B : Type u} {Q : Type v}
  [Group G] [TopologicalSpace G] [ChartedSpace ℝ G]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace Z] [ChartedSpace F Z] [IsManifold 𝓘(ℝ,F) ∞ Z]
  [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]
  [TopologicalSpace B] [ChartedSpace H B] [IsManifold 𝓘(ℝ,H) ∞ B]
  [NormedAddCommGroup K] [NormedSpace ℝ K]
  [TopologicalSpace Y] [ChartedSpace K Y] [IsManifold 𝓘(ℝ,K) ∞ Y]
  [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
  [TopologicalSpace Q] [ChartedSpace L Q] [IsManifold 𝓘(ℝ,L) ∞ Q]
  {π : Z→B} {φ : SmoothAction ℝ G F Z} {μ : M→ℝ} {hμ : Continuous μ} {i : Z→M}
local notation "IF" => 𝓘(ℝ,F)
local notation "IB" => 𝓘(ℝ,H)
local notation "IY" => 𝓘(ℝ,K)
local notation "IQ" => 𝓘(ℝ,L)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "Clock" => BookNativeMomentClock
local notation "Band" => BookNativeRawMomentBand (E:=E) (F:=F) μ hμ
local notation "Raw" => BookNativeRawRealPrincipalCharts (H:=H) π φ
local notation "HB" => BookNativeOrdinaryH2 (E:=H) (B:=B)
local notation "HQ" => BookNativeOrdinaryH2 (E:=L) (B:=Q)

omit [IsManifold IF ∞ Z] in
/-- Any two legitimate identifications of the same literal level
coming from the respective chosen bands differ by the actual
identity-starting comparison. Taking actual closed representatives
and the global integral primitive gives equality of their two
ordinary cohomology comparisons, with no quotient-isotopy premise. -/
theorem book_native_original_two_band_identifications_are_isotopic
    (P : Raw) (ψ : SmoothAction ℝ G E M) {a b c : ℝ}
    (A : Band a i) (D : Band b i) (ha : c≤a) (hb : c≤b) (hc : 0<c)
    (hA : ∀ g (p : Z×Clock a),A.map (φ.action g p.1,p.2)=ψ.action g (A.map p))
    (hD : ∀ g (p : Z×Clock b),D.map (φ.action g p.1,p.2)=ψ.action g (D.map p))
    (t : Clock c) (T : ClosedSubmanifold K Y E M) (q : Y→Q)
    (uA uD : Diffeomorph IF IY Z Y ∞) (fA fD : Diffeomorph IB IQ B Q ∞)
    (heA : ∀ z,T.inclusion (uA z)=A.slice (bookNativeClockWiden ha t) z)
    (heD : ∀ z,T.inclusion (uD z)=D.slice (bookNativeClockWiden hb t) z)
    (hfA : ∀ z,fA (π z)=q (uA z)) (hfD : ∀ z,fD (π z)=q (uD z)) :
    ∃ R : ℝ→Diffeomorph IB IQ B Q ∞, R 0=fD ∧ R 1=fA ∧
      ContMDiff (ModelWithCorners.prod IB IR) IQ ∞ (fun p : B×ℝ => R p.2 p.1) ∧
      ContMDiff (ModelWithCorners.prod IQ IR) IB ∞ (fun p : Q×ℝ => (R p.2).symm p.1) ∧
      (∀ x : HQ,bookNativeOrdinaryH2Diffeomorph fA x=bookNativeOrdinaryH2Diffeomorph fD x) ∧
      (∀ x : HB,(bookNativeOrdinaryH2Diffeomorph fA).symm x=
        (bookNativeOrdinaryH2Diffeomorph fD).symm x) := by
  obtain ⟨V,hV,_⟩ := book_native_two_band_quotient_family P ψ A D ha hb hc hA hD
  have hu (z : Z) : uD (bookNativeBandTransition A D ha hb (z,t))=uA z := by
    apply T.closedEmbedding.2.1
    exact (heD _).trans ((book_native_band_transition_slice A D ha hb (z,t)).trans (heA z).symm)
  have hComp (p : B) : fD (V.atClock t p)=fA p := by
    obtain ⟨z,rfl⟩ := P.projection_surjective p
    rw [hV,hfD,hu,hfA]
  let I := V.isotopy t
  let R (s : ℝ) := (I.atTime s).trans fD
  have h0 : R 0=fD := Diffeomorph.ext (fun x => congrArg fD (I.starts x))
  have h1 : R 1=fA := by
    apply Diffeomorph.ext
    intro x
    change fD ((I.atTime 1) x)=fA x
    exact (congrArg (fun d : Diffeomorph IB IB B B ∞ => fD (d x)) (V.isotopy_end t)).trans (hComp x)
  have hF : ContMDiff (ModelWithCorners.prod IB IR) IQ ∞ (fun p : B×ℝ => R p.2 p.1) :=
    fD.contMDiff.comp I.smooth
  have hG : ContMDiff (ModelWithCorners.prod IQ IR) IB ∞ (fun p : Q×ℝ => (R p.2).symm p.1) :=
    (V.isotopy_inverse_smooth t).comp ((fD.symm.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)
  let C (p : ℝ×B) : Q := R p.1 p.2
  have hC : ContMDiff (ModelWithCorners.prod IR IB) IQ ∞ C :=
    hF.comp (contMDiff_snd.prodMk contMDiff_fst)
  have hH (x : HQ) : bookNativeOrdinaryH2Diffeomorph fA x=bookNativeOrdinaryH2Diffeomorph fD x :=
    book_native_ordinary_h2_pullback_homotopy C hC 0 1 fD fA fD.contMDiff fA.contMDiff
      (fun y => congrArg (fun f : Diffeomorph IB IQ B Q ∞ => f y) h0)
      (fun y => congrArg (fun f : Diffeomorph IB IQ B Q ∞ => f y) h1) x
  refine ⟨R,h0,h1,hF,hG,hH,?_⟩
  intro x
  apply (bookNativeOrdinaryH2Diffeomorph fA).injective
  rw [LinearEquiv.apply_symm_apply,hH,LinearEquiv.apply_symm_apply]

variable [FiniteDimensional ℝ E] [T2Space M] [FiniteDimensional ℝ F] [FiniteDimensional ℝ K]

omit [FiniteDimensional ℝ H] [IsManifold IB ∞ B]
  [FiniteDimensional ℝ L] [IsManifold IQ ∞ Q] in
/-- Construct one identification with any genuine alternate principal
presentation, deriving compactness from the original proper moment;
no chosen smooth total/base lift is an input. -/
theorem book_native_proper_band_principal_quotient_identification {c : ℝ}
    (hP : IsProperMap μ) (S₀ : ClosedSubmanifold F Z E M) (A : Band c S₀.inclusion)
    (P : Raw) (ψ : SmoothAction ℝ G E M)
    (hA : ∀ g (p : Z×Clock c),A.map (φ.action g p.1,p.2)=ψ.action g (A.map p))
    (t : Clock c)
    (T : ClosedSubmanifold K Y E M) (χ : SmoothAction ℝ G K Y) (q : Y→Q)
    (C : BookNativeRawRealPrincipalCharts (H:=L) q χ)
    (hT : range T.inclusion=μ ⁻¹' {(t:ℝ)})
    (hE : ∀ g y,T.inclusion (χ.action g y)=ψ.action g (T.inclusion y)) :
    ∃ (u : Diffeomorph IF IY Z Y ∞) (f : Diffeomorph IB IQ B Q ∞),
      (∀ z,T.inclusion (u z)=A.slice t z) ∧ (∀ z,f (π z)=q (u z)) := by
  letI : CompactSpace Z := A.initial_compact S₀ hP
  letI : CompactSpace Y := book_native_scaled_proper_level_compact μ hP 1 (t:ℝ) one_ne_zero T
    (by simpa only [one_mul] using hT)
  let S := A.levelEmbedding t
  obtain ⟨u,hu,_⟩ := book_native_coincident_closed_embedding_diffeomorph S T
    ((A.slice_range t).trans hT.symm)
  have he (g : G) (z : Z) : u (φ.action g z)=χ.action g (u z) := by
    apply T.closedEmbedding.2.1
    rw [hu,hE,hu]
    exact hA g (z,t)
  obtain ⟨f,hf,_⟩ := book_native_raw_principal_quotient_diffeomorph P C u he
  exact ⟨u,f,hu,hf⟩

/-- For two independently chosen actual geometric bands, construct
both real comparisons to an arbitrary original principal reduction
of its shared moment level, their jointly smooth isotopy and inverse
family, and equality of the actual H² transports in both directions.
Common width is the true minimum; there is no auxiliary homotopy,
quotient comparison, or compatibility of trivializations supplied. -/
theorem book_native_original_proper_two_band_quotient_independence
    (hP : IsProperMap μ) (S₀ : ClosedSubmanifold F Z E M)
    (P : Raw) (ψ : SmoothAction ℝ G E M) {a b : ℝ}
    (A : Band a S₀.inclusion) (D : Band b S₀.inclusion)
    (hA : ∀ g (p : Z×Clock a),A.map (φ.action g p.1,p.2)=ψ.action g (A.map p))
    (hD : ∀ g (p : Z×Clock b),D.map (φ.action g p.1,p.2)=ψ.action g (D.map p))
    (r : ℝ) (hr : |r| < min a b)
    (T : ClosedSubmanifold K Y E M) (χ : SmoothAction ℝ G K Y) (q : Y→Q)
    (hT : range T.inclusion=μ ⁻¹' {r})
    (hE : ∀ g y,T.inclusion (χ.action g y)=ψ.action g (T.inclusion y))
    (hq : ContMDiff IY IQ ∞ q) (hFree : χ.IsFree)
    (hFiber : ∀ y,q ⁻¹' {q y}=χ.orbit y)
    (hTriv : BookNativeRawLocalPrincipalTrivializations (H:=L) q χ) :
    ∃ (uA uD : Diffeomorph IF IY Z Y ∞) (fA fD : Diffeomorph IB IQ B Q ∞)
      (R : ℝ→Diffeomorph IB IQ B Q ∞),
      (∀ z,T.inclusion (uA z)=A.slice ⟨r,abs_lt.mp (hr.trans_le (min_le_left a b))⟩ z) ∧
      (∀ z,T.inclusion (uD z)=D.slice ⟨r,abs_lt.mp (hr.trans_le (min_le_right a b))⟩ z) ∧
      (∀ z,fA (π z)=q (uA z)) ∧ (∀ z,fD (π z)=q (uD z)) ∧
      R 0=fD ∧ R 1=fA ∧
      ContMDiff (ModelWithCorners.prod IB IR) IQ ∞ (fun p : B×ℝ => R p.2 p.1) ∧
      ContMDiff (ModelWithCorners.prod IQ IR) IB ∞ (fun p : Q×ℝ => (R p.2).symm p.1) ∧
      (∀ x : HQ,bookNativeOrdinaryH2Diffeomorph fA x=bookNativeOrdinaryH2Diffeomorph fD x) ∧
      (∀ x : HB,(bookNativeOrdinaryH2Diffeomorph fA).symm x=
        (bookNativeOrdinaryH2Diffeomorph fD).symm x) := by
  let t : Clock (min a b) := ⟨r,abs_lt.mp hr⟩
  let C := bookNativeOriginalPrincipalAtlasFromTrivializations q χ hq hFree hFiber hTriv
  have ha := min_le_left a b
  have hb := min_le_right a b
  obtain ⟨uA,fA,heA,hfA⟩ := book_native_proper_band_principal_quotient_identification hP S₀ A
    P ψ hA (bookNativeClockWiden ha t) T χ q C hT hE
  obtain ⟨uD,fD,heD,hfD⟩ := book_native_proper_band_principal_quotient_identification hP S₀ D
    P ψ hD (bookNativeClockWiden hb t) T χ q C hT hE
  obtain ⟨R,h0,h1,hF,hG,hH,hInv⟩ := book_native_original_two_band_identifications_are_isotopic P
    ψ A D ha hb (lt_min A.positive D.positive) hA hD t T q uA uD fA fD heA heD hfA hfD
  exact ⟨uA,uD,fA,fD,R,heA,heD,hfA,hfD,h0,h1,hF,hG,hH,hInv⟩

#print axioms book_native_original_two_band_identifications_are_isotopic
#print axioms book_native_proper_band_principal_quotient_identification
#print axioms book_native_original_proper_two_band_quotient_independence
end CannasHarness.Smooth.Ch30NativeChern
