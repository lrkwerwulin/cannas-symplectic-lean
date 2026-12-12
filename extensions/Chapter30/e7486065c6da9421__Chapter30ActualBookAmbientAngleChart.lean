import CannasHarness.Chapter30ActualBookAngleClockParameters

/-! Apply the genuinely open principal-angle chart to the
actual original model diffeomorphism. The resulting additional
ambient chart has exactly the genuine Euclidean parameter
rectangle and its original moment coordinate, not an assumed
measure-compatible chart. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 22000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Topology Manifold TopologicalSpace
open scoped ContDiff Manifold CannasHarness.Smooth.Ch30BookCircle
namespace CannasHarness.Smooth.Ch30BookCircle
open Ch30ActualCircleCoupling

variable {n : ℕ} {B Z M F : Type*}
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace Z] [ChartedSpace F Z]
  [TopologicalSpace B] [ChartedSpace (EuclideanSpace ℝ (Fin (2*n))) B]
  [IsManifold 𝓘(ℝ,EuclideanSpace ℝ (Fin (2*n))) ∞ B]
  [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin (2*(n+1)))) M]
local notation "E" => EuclideanSpace ℝ (Fin (2*n))
local notation "V" => EuclideanSpace ℝ (Fin (2*(n+1)))
local notation "IE" => 𝓘(ℝ,E)
local notation "IV" => 𝓘(ℝ,V)
local notation "IZ" => 𝓘(ℝ,F)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IP" => ModelWithCorners.prod IE IR
local notation "IS" => ModelWithCorners.prod IP IR
local notation "IT" => 𝓘(ℝ,F×ℝ)

variable {c : ℝ} {U : Opens B} {D : Opens Z} {O : Opens M}
local notation "J" => nativeMomentInterval c
local notation "X" => (U×actualBookOpenTurn)×J

/-- A true additional chart in the original ambient manifold,
composed from a genuine principal angle chart and a genuine
open-band native diffeomorphism of the exact 30.6 type. -/
theorem actual_book_ambient_angle_chart_of_principal
    (hc : 0<c) (hU : Nonempty U) (b : B)
    (d : Diffeomorph IP IZ (U×actualBookOpenTurn) D ∞)
    (ψ : Diffeomorph IT IV (Z×J) O ∞) :
    ∃ e : OpenPartialHomeomorph V M,
      e.source=(actualBookAngleClockParameters (n:=n) U hU b c hc).source ∧
      ContMDiffOn IV IV ∞ e e.source ∧
      ∀ x∈e.source,
        let q := actualBookAngleClockParameters (n:=n) U hU b c hc x
        e x=(ψ (d q.1,q.2):M) := by
  let p := actualBookAngleClockParameters (n:=n) U hU b c hc
  let f : X→Z×J := fun q => (d q.1,q.2)
  let g : X→M := fun q => (ψ (f q):M)
  have hd : IsOpenEmbedding (fun q : U×actualBookOpenTurn => (d q:Z)) :=
    D.2.isOpenEmbedding_subtypeVal.comp d.toHomeomorph.isOpenEmbedding
  have hf : IsOpenEmbedding f := hd.prodMap IsOpenEmbedding.id
  have hψ : IsOpenEmbedding (fun q : Z×J => (ψ q:M)) :=
    O.2.isOpenEmbedding_subtypeVal.comp ψ.toHomeomorph.isOpenEmbedding
  have hg : IsOpenEmbedding g := hψ.comp hf
  haveI : Nonempty X := ⟨((Classical.choice hU,actualBookHalfTurn),⟨0,⟨neg_lt_zero.mpr hc,hc⟩⟩)⟩
  let q := hg.toOpenPartialHomeomorph g
  let e := p.trans q
  have hq : q.source=univ := IsOpenEmbedding.toOpenPartialHomeomorph_source ..
  have hSrc : e.source=p.source := by simp [e,hq]
  have hdS : ContMDiff IP IZ ∞ (fun q : U×actualBookOpenTurn => (d q:Z)) :=
    contMDiff_subtype_val.comp d.contMDiff
  have hfS : ContMDiff IS IT ∞ f := by
    rw [modelWithCornersSelf_prod]
    exact hdS.prodMap contMDiff_id
  have hgS : ContMDiff IS IV ∞ g := (contMDiff_subtype_val.comp ψ.contMDiff).comp hfS
  have hpS : ContMDiffOn IV IS ∞ p p.source := actual_book_angle_clock_parameter_smooth (n:=n) U hU b c hc
  have hSmooth : ContMDiffOn IV IV ∞ e e.source := by
    intro x hx
    change ContMDiffWithinAt IV IV ∞ (g∘p) e.source x
    have hxp : x∈p.source := hSrc ▸ hx
    exact (hgS.contMDiffAt.comp x (hpS.contMDiffAt (p.open_source.mem_nhds hxp))).contMDiffWithinAt
  exact ⟨e,hSrc,hSmooth,fun _ _ => rfl⟩

/-- For the original moment map and its exact 30.6 model
coordinate, the extra chart's clock is literally the original
moment everywhere on its true source. -/
theorem actual_book_ambient_angle_chart_moment
    (hc : 0<c) (hU : Nonempty U) (b : B)
    (d : Diffeomorph IP IZ (U×actualBookOpenTurn) D ∞)
    (ψ : Diffeomorph IT IV (Z×J) O ∞)
    (μ : M→ℝ) (hμ : ∀ p : Z×J, μ (ψ p:M)=(p.2:ℝ)) :
    ∃ e : OpenPartialHomeomorph V M,
      e.source=bookAmbientAngleClockCoordinates n ⁻¹'
        ((bookActualPrincipalBaseDomain (n:=n) U b×ˢIoo 0 1)×ˢIoo (-c) c) ∧
      ContMDiffOn IV IV ∞ e e.source ∧
      (∀ x∈e.source,
        let q := actualBookAngleClockParameters (n:=n) U hU b c hc x
        e x=(ψ (d q.1,q.2):M)) ∧
      (∀ x∈e.source, μ (e x)=(bookAmbientAngleClockCoordinates n x).2) := by
  obtain ⟨e,hs,hd,hE⟩ := actual_book_ambient_angle_chart_of_principal hc hU b d ψ
  refine ⟨e,hs.trans (actual_book_angle_clock_parameter_source (n:=n) U hU b c hc),hd,hE,?_⟩
  intro x hx
  have hx' : x∈(actualBookAngleClockParameters (n:=n) U hU b c hc).source := hs ▸ hx
  rw [hE x hx,hμ]
  exact (actual_book_angle_clock_parameter_apply (n:=n) U hU b c hc x hx').2.2

#print axioms actual_book_ambient_angle_chart_of_principal
#print axioms actual_book_ambient_angle_chart_moment
end CannasHarness.Smooth.Ch30BookCircle
