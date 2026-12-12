import CannasHarness.Chapter30ActualNativeEmbeddedCorestriction
import CannasHarness.Chapter30ActualNativeMarkedQuotientDiffeomorph

/-! Actual quotient comparison for coincident original regular levels.
Preserve the two given quotient atlases and both exact form transports.
No old flow graph, implicit equality of smooth structures, or comparison
diffeomorphism is assumed. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4800000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Function Topology Manifold
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30NativeChern

section Pullback
variable {F E H Z M B : Type*}
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace Z] [ChartedSpace F Z]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [NormedAddCommGroup H] [NormedSpace ℝ H] [TopologicalSpace B] [ChartedSpace H B]
local notation "IF" => 𝓘(ℝ,F)
local notation "IE" => 𝓘(ℝ,E)
local notation "IB" => 𝓘(ℝ,H)

/-- Literal chain rule for smooth-map pullback in the native tangent
frames, in any alternating degree. -/
theorem book_native_pullback_comp_exact {k : ℕ} (a : Z→M) (b : M→B)
    (ha : ContMDiff IF IE ∞ a) (hb : ContMDiff IE IB ∞ b) (Omega : Form H B k) :
    (Form.pullback (b ∘ a) Omega : Form F Z k)=
      Form.pullback (E:=F) (F:=E) a (Form.pullback (E:=E) (F:=H) b Omega) := by
  funext z
  apply ContinuousAlternatingMap.ext
  intro w
  have h := mfderiv_comp z (hb.mdifferentiableAt (by simp)) (ha.mdifferentiableAt (by simp))
  change Omega (b (a z)) (fun j => (show F→L[ℝ]H from mfderiv IF IB (b ∘ a) z) (w j)) =
    Omega (b (a z)) (fun j => (show E→L[ℝ]H from mfderiv IE IB b (a z))
      ((show F→L[ℝ]E from mfderiv IF IE a z) (w j)))
  rw [h]
  rfl

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [NormedAddCommGroup H] [NormedSpace ℝ H] [TopologicalSpace B] [ChartedSpace H B] in
theorem book_native_pullback_id_exact {k : ℕ} (Omega : Form F Z k) :
    (Form.pullback (id : Z→Z) Omega : Form F Z k)=Omega := by
  funext z
  apply ContinuousAlternatingMap.ext
  intro w
  change Omega z (fun j => (show F→L[ℝ]F from mfderiv IF IF id z) (w j))=Omega z w
  rw [mfderiv_id]
  rfl
end Pullback

universe u v
variable {G F E H K L Z M Y : Type*} {B : Type u} {Q : Type v}
  [Group G] [TopologicalSpace G] [ChartedSpace ℝ G]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace Z] [ChartedSpace F Z] [IsManifold 𝓘(ℝ,F) ∞ Z]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
  [NormedAddCommGroup H] [NormedSpace ℝ H] [TopologicalSpace B] [ChartedSpace H B]
  [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K]
  [TopologicalSpace Y] [ChartedSpace K Y] [IsManifold 𝓘(ℝ,K) ∞ Y]
  [NormedAddCommGroup L] [NormedSpace ℝ L] [TopologicalSpace Q] [ChartedSpace L Q]
local notation "IF" => 𝓘(ℝ,F)
local notation "IB" => 𝓘(ℝ,H)
local notation "IY" => 𝓘(ℝ,K)
local notation "IQ" => 𝓘(ℝ,L)

omit [Group G] [TopologicalSpace G] [ChartedSpace ℝ G]
  [FiniteDimensional ℝ F] [FiniteDimensional ℝ E] [T2Space M]
  [NormedAddCommGroup H] [NormedSpace ℝ H] [TopologicalSpace B] [ChartedSpace H B]
  [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K]
  [TopologicalSpace Y] [ChartedSpace K Y] [IsManifold 𝓘(ℝ,K) ∞ Y]
  [NormedAddCommGroup L] [NormedSpace ℝ L] [TopologicalSpace Q] [ChartedSpace L Q] in
/-- Compactness is of the actual proper moment fiber, including the
signed change of the moment's period-one coordinate. -/
theorem book_native_scaled_proper_level_compact
    (μ : M→ℝ) (hP : IsProperMap μ) (k r : ℝ) (hk : k≠0)
    (S : ClosedSubmanifold F Z E M)
    (hRange : range S.inclusion=(fun m => k*μ m) ⁻¹' {r}) : CompactSpace Z := by
  have he : range S.inclusion=μ ⁻¹' {r/k} := by
    rw [hRange]
    ext m
    change k*μ m=r ↔ μ m=r/k
    rw [eq_div_iff hk,mul_comm]
  have hC := S.closedEmbedding.2.2 _ (hP.isCompact_preimage (isCompact_singleton (x:=r/k)))
  rw [←he,preimage_range] at hC
  exact ⟨hC⟩

/-- Two arbitrary principal reductions of the same actual compact
moment level. Both embedding diagrams, total equivariance, both
projection diagrams, and both form transports are retained. -/
theorem book_native_coincident_level_reductions [CompactSpace Z] [CompactSpace Y]
    (ψ : SmoothAction ℝ G E M) (φ : SmoothAction ℝ G F Z) (χ : SmoothAction ℝ G K Y)
    (i : ClosedSubmanifold F Z E M) (j : ClosedSubmanifold K Y E M)
    (hRange : range i.inclusion=range j.inclusion)
    (hI : ∀ g z,i.inclusion (φ.action g z)=ψ.action g (i.inclusion z))
    (hJ : ∀ g y,j.inclusion (χ.action g y)=ψ.action g (j.inclusion y))
    (π : Z→B) (q : Y→Q)
    (A : BookNativeRawRealPrincipalCharts (H:=H) π φ)
    (C : BookNativeRawRealPrincipalCharts (H:=L) q χ)
    (Omega : Form E M 2) (ωA : Form H B 2) (ωC : Form L Q 2)
    (hRA : (Form.pullback i.inclusion Omega : Form F Z 2)=Form.pullback π ωA)
    (hRC : (Form.pullback j.inclusion Omega : Form K Y 2)=Form.pullback q ωC) :
    ∃ (e : Diffeomorph IF IY Z Y ∞) (f : Diffeomorph IB IQ B Q ∞),
      (∀ z,j.inclusion (e z)=i.inclusion z) ∧
      (∀ y,i.inclusion (e.symm y)=j.inclusion y) ∧
      (∀ g z,e (φ.action g z)=χ.action g (e z)) ∧
      (∀ z,f (π z)=q (e z)) ∧ (∀ y,f.symm (q y)=π (e.symm y)) ∧
      (Form.pullback f ωC : Form H B 2)=ωA ∧
      (Form.pullback f.symm ωA : Form L Q 2)=ωC := by
  obtain ⟨e,hE,hEinv⟩ := book_native_coincident_closed_embedding_diffeomorph i j hRange
  have he (g : G) (z : Z) : e (φ.action g z)=χ.action g (e z) := by
    apply j.closedEmbedding.2.1
    rw [hE,hJ,hE,hI]
  obtain ⟨f,hF,hFinv⟩ := book_native_raw_principal_quotient_diffeomorph A C e he
  have hb : (Form.pullback f ωC : Form H B 2)=ωA := by
    apply A.pullback_injective 2
    change (Form.pullback π (Form.pullback f ωC) : Form F Z 2)=Form.pullback π ωA
    rw [←book_native_pullback_comp_exact π f A.projectionSmooth f.contMDiff,
      show f ∘ π=q ∘ e from funext hF,
      book_native_pullback_comp_exact e q e.contMDiff C.projectionSmooth,←hRC,
      ←book_native_pullback_comp_exact e j.inclusion e.contMDiff j.closedEmbedding.1.1,
      show j.inclusion ∘ e=i.inclusion from funext hE,hRA]
  refine ⟨e,f,hE,hEinv,he,hF,hFinv,hb,?_⟩
  rw [←hb,←book_native_pullback_comp_exact f.symm f f.symm.contMDiff f.contMDiff,
    show (f : B→Q) ∘ f.symm=id from funext f.apply_symm_apply,book_native_pullback_id_exact]

#print axioms book_native_pullback_comp_exact
#print axioms book_native_pullback_id_exact
#print axioms book_native_scaled_proper_level_compact
#print axioms book_native_coincident_level_reductions
end CannasHarness.Smooth.Ch30NativeChern
