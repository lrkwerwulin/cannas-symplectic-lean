import CannasHarness.Chapter30ActualNativeRawBandAffineReduction
import CannasHarness.Chapter30ActualNativeChernAffineClass

/-! Assemble the original proper circle family's actual level
reductions and literal period-one affine Chern formula from
the raw signed ambient tube of 30.6, not from the conclusion
of Proposition 30.7. The raw tube itself is a geometric input. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 7500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology Manifold Function
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30NativeChern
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

omit [TopologicalSpace G] [Group G] [ChartedSpace ℝ G] [IsManifold 𝓘(ℝ,ℝ) ∞ G]
  [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
  [FiniteDimensional ℝ F] [IsManifold 𝓘(ℝ,F) ∞ Z]
  [FiniteDimensional ℝ H] [IsManifold 𝓘(ℝ,H) ∞ B] [T2Space B] in
private theorem book_native_physical_pullback_smul
    (f : Z→B) (a : ℝ) (A : Form H B 2) :
    (Form.pullback (E:=F) f (a • A) : Form F Z 2)=a • Form.pullback f A := by
  funext z
  ext v
  rfl

/-- The original regular-band geometry supplies actual slices
of the same physical ambient manifold. In the literal period-one
moment coordinate ν=k μ, the ordinary class is [ω₀]+r c₁.
Both k and c₁ are computed from the actual multiplicative
marking and the original principal charts; no normalized
curvature, lifted cover or affine reduced form is assumed. -/
theorem book_native_original_proper_circle_raw_band_chern
    (ψ : SmoothAction ℝ G E M) (φ : SmoothAction ℝ G F Z)
    (μ : M→ℝ) (hμ : ContMDiff IE IR ∞ μ) (hProper : IsProperMap μ)
    (S₀ : ClosedSubmanifold F Z E M)
    (π : Z→B) (P : BookNativeRawRealPrincipalCharts (H:=H) π φ)
    (w : SymplecticForm E M) (ω₀ : SymplecticForm H B)
    (hZeroReduction : (Form.pullback S₀.inclusion w.form : Form F Z 2)=Form.pullback π ω₀.form)
    (α : Form F Z 1) (hα : α.IsSmooth)
    (hNorm : ∀ z,Form.eval₁ (E:=F) α z (bookNativeRealCircleOrbitJet (F:=F) φ z)=1)
    (hInv : ∀ g z (v : F),Form.eval₁ α (φ.action g z)
      ((show F→L[ℝ]F from mfderiv IF IF (φ.action g) z) v)=Form.eval₁ α z v)
    (c : ℝ) (d : BookNativeRawMomentBand (E:=E) (F:=F) μ hμ.continuous c S₀.inclusion)
    (hTensor : d.SignedTensor w.form (Form.pullback S₀.inclusion w.form) α)
    (hEquiv : ∀ g (p : Z×BookNativeMomentClock c),d.map (φ.action g p.1,p.2)=ψ.action g (d.map p))
    (j : Mark) (hMul : ∀ a b,j (a*b)=j a*j b) :
    letI : CompactSpace Z := d.initial_compact S₀ hProper
    letI : CompactSpace B := P.base_compact
    let A := P.markedAtlas j hMul
    let k := bookNativeMarkGain j
    ∃ (β : Form H B 2) (hβs : β.IsSmooth) (hβc : β.IsClosed),
      Form.exteriorDerivative α=Form.pullback π (k • β) ∧
      bookNativeIntegralCechComparison (E:=H) A.chern=bookNativeNegativeCurvatureClass β hβs hβc ∧
      ∀ r : ℝ,|r| < |k| * c →
        ∃ (S : ClosedSubmanifold F Z E M) (v : SymplecticForm H B),
          range S.inclusion=(fun x => k*μ x) ⁻¹' {r} ∧
          (∀ g z,S.inclusion (φ.action g z)=ψ.action g (S.inclusion z)) ∧
          (r=0 → ∀ z,S.inclusion z=S₀.inclusion z) ∧
          (∀ x∈range S.inclusion,Surjective (show E→L[ℝ]ℝ from mfderiv IE IR μ x)) ∧
          (Form.pullback S.inclusion w.form : Form F Z 2)=Form.pullback π v.form ∧
          v.form=ω₀.form-r • β ∧
          bookNativeOrdinaryH2Class
            (bookNativeClosedTwoFromForm v.form v.isSymplectic.1 v.isSymplectic.2.1)=
          bookNativeOrdinaryH2Class
            (bookNativeClosedTwoFromForm ω₀.form ω₀.isSymplectic.1 ω₀.isSymplectic.2.1)+
            r • bookNativeIntegralCechComparison (E:=H) A.chern := by
  letI : T2Space Z := T2Space.of_injective_continuous S₀.closedEmbedding.2.1
    S₀.closedEmbedding.1.1.continuous
  letI : CompactSpace Z := d.initial_compact S₀ hProper
  letI : CompactSpace B := P.base_compact
  let A := P.markedAtlas j hMul
  let k := bookNativeMarkGain j
  have hk : k≠0 := book_native_mark_gain_ne_zero j
  let a : Form F Z 1 := k⁻¹ • α
  have ha : a.IsSmooth :=
    (bookNativeSmoothForms (E:=F) (B:=Z) 1).smul_mem _ (show α∈bookNativeSmoothForms 1 from hα)
  have hInv' (g : Circle) (p : Z) (v : F) :
      Form.eval₁ a ((bookNativeMarkedStockAction j hMul φ).action g p)
        ((show F→L[ℝ]F from mfderiv IF IF ((bookNativeMarkedStockAction j hMul φ).action g) p) v)=Form.eval₁ a p v := by
    change Form.eval₁ (k⁻¹ • α) (φ.action (j g) p)
      ((show F→L[ℝ]F from mfderiv IF IF (φ.action (j g)) p) v)=Form.eval₁ (k⁻¹ • α) p v
    rw [book_native_eval_one_form_smul,book_native_eval_one_form_smul,hInv]
  obtain ⟨β,hβs,hβc,hBasic,hClass⟩ :=
    book_native_stock_connection_constructs_basic_curvature A a ha hInv'
      (book_native_marked_atlas_connection_unit j hMul φ α hNorm)
  let κ : Form H B 2 := k • β
  have hκ : κ.IsSmooth ∧ κ.IsClosed := Ch16LocalExteriorCalculus.smul_smooth_closed k β hβs hβc
  have hκBasic : Form.exteriorDerivative α=Form.pullback π κ := by
    have hD := congrArg (fun α : Form F Z 2 => k • α) hBasic
    change k • Form.exteriorDerivative (k⁻¹ • α)=k • Form.pullback π β at hD
    rw [book_native_form_exterior_smul,smul_smul,mul_inv_cancel₀ hk,one_smul] at hD
    exact hD.trans (book_native_physical_pullback_smul π k β).symm
  have hTensor' : d.SignedTensor w.form (Form.pullback π ω₀.form) α := hZeroReduction ▸ hTensor
  refine ⟨β,hβs,hβc,hκBasic,hClass,?_⟩
  intro r hr
  have ht : |r/k| < c := by
    rw [abs_div]
    exact (div_lt_iff₀ (abs_pos.mpr hk)).2 (by simpa only [mul_comm] using hr)
  let t : BookNativeMomentClock c := ⟨r/k,abs_lt.mp ht⟩
  have htk : (t:ℝ)*k=r := div_mul_cancel₀ r hk
  let S := d.levelEmbedding t
  have hRange : range S.inclusion=(fun x => k*μ x) ⁻¹' {r} := by
    change range (d.slice t)=_
    rw [d.slice_range t]
    ext x
    change μ x=(t:ℝ) ↔ k*μ x=r
    constructor
    · intro hx
      rw [hx,mul_comm k,htk]
    · intro hx
      apply mul_left_cancel₀ hk
      rw [hx,mul_comm k,htk]
  have hEquiv' (g : G) (z : Z) :
      S.inclusion (φ.action g z)=ψ.action g (S.inclusion z) := hEquiv g (z,t)
  have hAtZero (h : r=0) (z : Z) : S.inclusion z=S₀.inclusion z := by
    have hz : t=bookNativeBandZero c d.positive := Subtype.ext (by change r/k=0; rw [h,zero_div])
    change d.map (z,t)=_
    rw [hz]
    exact d.zero z
  have hReg (x : M) (hx : x∈range S.inclusion) :
      Surjective (show E→L[ℝ]ℝ from mfderiv IE IR μ x) := by
    change x∈range (d.slice t) at hx
    rw [d.slice_range t] at hx
    exact d.level_regular hμ t x hx
  obtain ⟨hv,hvPull⟩ := book_native_raw_band_affine_reduced d P w ω₀ α κ hκ.1 hκ.2 hκBasic hNorm hTensor' t
  let v : SymplecticForm H B := ⟨ω₀.form-(t:ℝ) • κ,hv⟩
  have hAff : v.form=ω₀.form-r • β := by
    change ω₀.form-(t:ℝ) • (k • β)=_
    rw [smul_smul,htk]
  refine ⟨S,v,hRange,hEquiv',hAtZero,hReg,hvPull,hAff,?_⟩
  have hPlus : v.form=ω₀.form+(-r) • β :=
    (hAff.trans (sub_eq_add_neg _ _)).trans
      (congrArg (fun W : Form H B 2 => ω₀.form+W) (neg_smul r β).symm)
  have hVclass := book_native_chern_affine_class_of_forms A.chern ω₀.form v.form β
    ω₀.isSymplectic.1 ω₀.isSymplectic.2.1 v.isSymplectic.1 v.isSymplectic.2.1 hβs hβc
    (-r) hPlus hClass
  let cl := bookNativeIntegralCechComparison (E:=H) A.chern
  let wc := bookNativeOrdinaryH2Class
    (bookNativeClosedTwoFromForm ω₀.form ω₀.isSymplectic.1 ω₀.isSymplectic.2.1)
  have hSign : wc-(-r) • cl=wc+r • cl :=
    (congrArg (fun X : BookNativeOrdinaryH2 (E:=H) (B:=B) => wc-X) (neg_smul r cl)).trans
      (sub_neg_eq_add _ _)
  exact hVclass.trans hSign

#print axioms book_native_original_proper_circle_raw_band_chern
end CannasHarness.Smooth.Ch30NativeChern
