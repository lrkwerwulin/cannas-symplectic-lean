import CannasHarness.Chapter30ActualNativeBandIsotopy
import CannasHarness.Chapter30ActualNativeH2DiffeomorphPullback
import CannasHarness.CodexAIGCChapter26CylinderEndpointCore

/-! The actual ordinary H² comparison between the two endpoint
pullbacks. Use the exact historical native integral homotopy
primitive, put its measured exterior derivative into the ordinary
closed-forms/mod-exact quotient, and specialize to the true
identity-starting band isotopy. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4900000
noncomputable section
open Set Filter Function Topology TopologicalSpace Manifold
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30NativeChern
open Ch26InvariantExtension

section ActualH2Homotopy
variable {E H B Q : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
  [TopologicalSpace B] [ChartedSpace E B] [IsManifold 𝓘(ℝ,E) ∞ B]
  [TopologicalSpace Q] [ChartedSpace H Q] [IsManifold 𝓘(ℝ,H) ∞ Q]
local notation "IB" => 𝓘(ℝ,E)
local notation "IQ" => 𝓘(ℝ,H)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IC" => ModelWithCorners.prod IR IB
local notation "HQ" => BookNativeOrdinaryH2 (E:=H) (B:=Q)
local notation "DQ" => LinearMap.range (bookNativeExactTwo (E:=H) (B:=Q))

/-- Equal pullbacks at the actual endpoints of a genuine smooth
homotopy. The equality is obtained using the literal smooth
global integral primitive, not an abstract homotopy-invariance
assumption or a change of the definition of de Rham classes. -/
theorem book_native_ordinary_h2_pullback_homotopy (F : ℝ×B→Q)
    (hF : ContMDiff IC IQ ∞ F) (a b : ℝ)
    (f g : B→Q) (hf : ContMDiff IB IQ ∞ f) (hg : ContMDiff IB IQ ∞ g)
    (ha : ∀ x,F (a,x)=f x) (hb : ∀ x,F (b,x)=g x)
    (x : HQ) :
    bookNativeOrdinaryH2Pullback g hg x=bookNativeOrdinaryH2Pullback f hf x := by
  obtain ⟨A,rfl⟩ := Submodule.mkQ_surjective DQ x
  change bookNativeOrdinaryH2Pullback g hg (bookNativeOrdinaryH2Class A)=
    bookNativeOrdinaryH2Pullback f hf (bookNativeOrdinaryH2Class A)
  simp only [book_native_h2_pullback_rep]
  apply (book_native_h2_eq_iff _ _).mpr
  let theta := manifoldCylinderPrimitive (E:=E) (k:=1) F A.1.1 a b
  refine ⟨theta,manifoldCylinderPrimitive_smooth F hF A.1.1 A.1.2 a b,?_⟩
  have he := manifoldCylinderPrimitive_endpoint (k:=1) F hF A.1.1 A.1.2
    (book_native_closed_two_actual_closed A) a b
  rw [funext ha,funext hb] at he
  exact he.symm

theorem book_native_ordinary_h2_identity_pullback (x : BookNativeOrdinaryH2 (E:=E) (B:=B)) :
    bookNativeOrdinaryH2Pullback (id : B→B) contMDiff_id x=x := by
  let D := LinearMap.range (bookNativeExactTwo (E:=E) (B:=B))
  obtain ⟨A,rfl⟩ := Submodule.mkQ_surjective D x
  exact book_native_h2_pullback_form id contMDiff_id A A (book_native_pullback_id_exact A.1.1)

end ActualH2Homotopy

variable {E B : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace B] [ChartedSpace E B] [IsManifold 𝓘(ℝ,E) ∞ B]
  {c : ℝ} {hc : 0<c}
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IB" => 𝓘(ℝ,E)
local notation "IC" => ModelWithCorners.prod IR IB
local notation "HB" => BookNativeOrdinaryH2 (E:=E) (B:=B)

/-- The genuine identity-starting comparison of the two selected
bands acts as identity on every ordinary degree-two class. -/
theorem BookNativeBandQuotientFamily.h2_pullback_eq_self
    (Q : BookNativeBandQuotientFamily (H:=E) B c hc)
    (t : BookNativeMomentClock c) (x : HB) :
    bookNativeOrdinaryH2Diffeomorph (Q.atClock t) x=x := by
  let I := Q.isotopy t
  let F (p : ℝ×B) : B := I.atTime p.1 p.2
  have hF : ContMDiff IC IB ∞ F :=
    I.smooth.comp (contMDiff_snd.prodMk contMDiff_fst)
  have h0 (z : B) : F (0,z)=id z := I.starts z
  have h1 (z : B) : F (1,z)=Q.atClock t z :=
    congrArg (fun d : Diffeomorph IB IB B B ∞ => d z) (Q.isotopy_end t)
  exact (book_native_ordinary_h2_pullback_homotopy F hF 0 1 id (Q.atClock t)
    contMDiff_id (Q.atClock t).contMDiff h0 h1 x).trans (book_native_ordinary_h2_identity_pullback x)

theorem BookNativeBandQuotientFamily.h2_inverse_pullback_eq_self
    (Q : BookNativeBandQuotientFamily (H:=E) B c hc)
    (t : BookNativeMomentClock c) (x : HB) :
    (bookNativeOrdinaryH2Diffeomorph (Q.atClock t)).symm x=x := by
  apply (bookNativeOrdinaryH2Diffeomorph (Q.atClock t)).injective
  rw [LinearEquiv.apply_symm_apply,Q.h2_pullback_eq_self]

#print axioms book_native_ordinary_h2_pullback_homotopy
#print axioms book_native_ordinary_h2_identity_pullback
#print axioms BookNativeBandQuotientFamily.h2_pullback_eq_self
#print axioms BookNativeBandQuotientFamily.h2_inverse_pullback_eq_self
end CannasHarness.Smooth.Ch30NativeChern
