import CannasHarness.Chapter30ActualNativeTwoBandTransition
import CannasHarness.Chapter30ActualNativeMarkedQuotientDiffeomorph

/-! Descend the actual two-band transition, including its entire
parameter and inverse parameter, to the actual original principal
quotient. A family of individually smooth slices is not sufficient. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4900000
noncomputable section
open Set Function Filter Topology TopologicalSpace Manifold
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30NativeChern
universe v
variable {G F H Z : Type*} {B : Type v}
  [Group G] [TopologicalSpace G] [ChartedSpace ℝ G]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace Z] [ChartedSpace F Z]
  [NormedAddCommGroup H] [NormedSpace ℝ H] [TopologicalSpace B] [ChartedSpace H B]
  {π : Z→B} {φ : SmoothAction ℝ G F Z} {c : ℝ}
local notation "IF" => 𝓘(ℝ,F)
local notation "IB" => 𝓘(ℝ,H)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IZC" => 𝓘(ℝ,F×ℝ)
local notation "IBC" => ModelWithCorners.prod IB IR
local notation "Clock" => BookNativeMomentClock
local notation "Raw" => BookNativeRawRealPrincipalCharts (H:=H) π φ

/-- A smooth family of equivariant maps has a jointly smooth
descended family in the actual quotient atlas. -/
theorem book_native_joint_family_quotient_descent (P : Raw) (g : Z×Clock c→Z)
    (hg : ContMDiff IZC IF ∞ g)
    (hG : ∀ a (p : Z×Clock c),g (φ.action a p.1,p.2)=φ.action a (g p)) :
    ∃ f : B×Clock c→B,ContMDiff IBC IB ∞ f ∧
      ∀ z t,f (π z,t)=π (g (z,t)) := by
  classical
  let s (b : B) := (P.projection_surjective b).choose
  have hS (b : B) : π (s b)=b := (P.projection_surjective b).choose_spec
  let f (p : B×Clock c) := π (g (s p.1,p.2))
  have hF (z : Z) (t : Clock c) : f (π z,t)=π (g (z,t)) := by
    obtain ⟨a,ha⟩ := P.same_fiber (hS (π z))
    change π (g (s (π z),t))=π (g (z,t))
    rw [←ha,hG a (z,t),P.projectionInvariant]
  refine ⟨f,?_,hF⟩
  intro p
  obtain ⟨j,hj⟩ := P.cover.covers p.1
  have hN := (P.cover.open_opens j).mem_nhds hj
  have hLoc : ContMDiffAt IBC IZC ∞ (fun q : B×Clock c => (P.sec j q.1,q.2)) p := by
    rw [modelWithCornersSelf_prod]
    exact ((P.secSmooth j).contMDiffAt hN |>.comp p contMDiff_fst.contMDiffAt).prodMk
      contMDiff_snd.contMDiffAt
  have hSComp : ContMDiffAt IBC IB ∞ (fun q : B×Clock c => π (g (P.sec j q.1,q.2))) p :=
    P.projectionSmooth.contMDiffAt.comp p (hg.contMDiffAt.comp p hLoc)
  apply hSComp.congr_of_eventuallyEq
  filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds hN] with q hq
  exact (congrArg (fun x => f (x,q.2)) (P.secProject j q.1 hq)).symm.trans (hF (P.sec j q.1) q.2)

/-- A single native family on the actual open clock with both
forward and inverse smooth parameter dependence. -/
structure BookNativeBandQuotientFamily (B : Type v)
    [TopologicalSpace B] [ChartedSpace H B] (c : ℝ) (hc : 0<c) where
  atClock : Clock c→Diffeomorph IB IB B B ∞
  starts : ∀ b,atClock (bookNativeBandZero c hc) b=b
  smooth : ContMDiff IBC IB ∞ (fun p : B×Clock c => atClock p.2 p.1)
  inverseSmooth : ContMDiff IBC IB ∞ (fun p : B×Clock c => (atClock p.2).symm p.1)

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] {μ : M→ℝ} {hμ : Continuous μ}
  {i : Z→M} {a b : ℝ}
local notation "Band" => BookNativeRawMomentBand (E:=E) (F:=F) μ hμ

/-- The original base is not re-equipped with a transported
smooth structure. Both actual quotient diagrams hold on each clock,
and the true common zero slice forces literal identity at zero. -/
theorem book_native_two_band_quotient_family (P : Raw) (ψ : SmoothAction ℝ G E M)
    (A : Band a i) (D : Band b i) (ha : c≤a) (hb : c≤b) (hc : 0<c)
    (hA : ∀ g (p : Z×Clock a),A.map (φ.action g p.1,p.2)=ψ.action g (A.map p))
    (hD : ∀ g (p : Z×Clock b),D.map (φ.action g p.1,p.2)=ψ.action g (D.map p)) :
    ∃ Q : BookNativeBandQuotientFamily (H:=H) B c hc,
      (∀ z t,Q.atClock t (π z)=π (bookNativeBandTransition A D ha hb (z,t))) ∧
      (∀ z t,(Q.atClock t).symm (π z)=π (bookNativeBandTransition D A hb ha (z,t))) := by
  let e := bookNativeBandTransition A D ha hb
  let d := bookNativeBandTransition D A hb ha
  obtain ⟨f,hf,hF⟩ := book_native_joint_family_quotient_descent P e
    (book_native_band_transition_smooth A D ha hb)
    (book_native_band_transition_equivariant A D ha hb φ ψ hA hD)
  obtain ⟨g,hg,hG⟩ := book_native_joint_family_quotient_descent P d
    (book_native_band_transition_smooth D A hb ha)
    (book_native_band_transition_equivariant D A hb ha φ ψ hD hA)
  have hGF (t : Clock c) (q : B) : g (f (q,t),t)=q := by
    obtain ⟨z,rfl⟩ := P.projection_surjective q
    rw [hF,hG]
    exact congrArg π (book_native_band_transition_inverse A D ha hb (z,t))
  have hFG (t : Clock c) (q : B) : f (g (q,t),t)=q := by
    obtain ⟨z,rfl⟩ := P.projection_surjective q
    rw [hG,hF]
    exact congrArg π (book_native_band_transition_inverse D A hb ha (z,t))
  let Q (t : Clock c) : Diffeomorph IB IB B B ∞ := by
    have ht : ContMDiff IB IBC ∞ (fun q : B => (q,t)) := contMDiff_id.prodMk contMDiff_const
    exact ⟨⟨fun q => f (q,t),fun q => g (q,t),hGF t,hFG t⟩,hf.comp ht,hg.comp ht⟩
  have hZero (q : B) : Q (bookNativeBandZero c hc) q=q := by
    obtain ⟨z,rfl⟩ := P.projection_surjective q
    change f (π z,bookNativeBandZero c hc)=π z
    rw [hF]
    exact congrArg π (book_native_band_transition_zero A D ha hb hc z)
  exact ⟨⟨Q,hZero,hf,hg⟩,hF,hG⟩

#print axioms book_native_joint_family_quotient_descent
#print axioms book_native_two_band_quotient_family
end CannasHarness.Smooth.Ch30NativeChern
