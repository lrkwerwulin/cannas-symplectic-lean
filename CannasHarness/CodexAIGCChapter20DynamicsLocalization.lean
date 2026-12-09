import CannasHarness.CodexAIGCChapter20NativeChartDynamics

/-! # Localization in the native atlas
Cannas da Silva §20.3, Theorem 20.10, PDF 131:b004.
We prove the native-atlas version and the direction from the original
all-compatible-charts antecedent to intrinsic Hamilton dynamics. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open scoped ContDiff Manifold
open Set Filter Topology

namespace CannasHarness.Smooth.Ch20Bundle

open Variation.Ch19

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "I" => 𝓘(ℝ,E)
local notation "IT" => ModelWithCorners.tangent 𝓘(ℝ,E)
local notation "IC" => 𝓘(ℝ,CotangentModel E)
local notation "R" => 𝓘(ℝ,ℝ)

omit [NormedSpace ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M] in
/-- A continuous path near an interior time stays in the selected open
chart throughout some nondegenerate closed subinterval around that time. -/
theorem exists_closed_interval_mapsTo_chart (γ : ℝ → M) (p : M) {a b t : ℝ}
    (ht : t ∈ Ioo a b) (hc : ContinuousAt γ t) (hp : γ t ∈ (chartAt E p).source) :
    ∃ s u : ℝ, a ≤ s ∧ u ≤ b ∧ t ∈ Ioo s u ∧
      MapsTo γ (Icc s u) (chartAt E p).source := by
  let A := Ioo a b ∩ γ ⁻¹' (chartAt E p).source
  have hA : A ∈ nhds t :=
    inter_mem (isOpen_Ioo.mem_nhds ht) (hc ((chartAt E p).open_source.mem_nhds hp))
  obtain ⟨l, r, htr, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp hA
  obtain ⟨s, hls, hst⟩ := exists_between htr.1
  obtain ⟨u, htu, hur⟩ := exists_between htr.2
  have hsu : Icc s u ⊆ Ioo l r :=
    fun x hx ↦ ⟨hls.trans_le hx.1, hx.2.trans_lt hur⟩
  have hsA : s ∈ A := hsub ⟨hls, hst.trans htr.2⟩
  have huA : u ∈ A := hsub ⟨htr.1.trans htu, hur⟩
  exact ⟨s, u, hsA.1.1.le, huA.1.2.le, ⟨hst, htu⟩, fun _ hx ↦ (hsub (hsu hx)).2⟩

/-- The native-atlas Euler–Lagrange condition on all chart-contained
nondegenerate subintervals. -/
def EulerLagrangeOnNativeAtlas (F : TangentBundle I M → ℝ) (γ : ℝ → M)
    (a b : ℝ) : Prop :=
  ∀ (p : M) (s u : ℝ), a ≤ s → u ≤ b → s < u →
    MapsTo γ (Icc s u) (chartAt E p).source →
    Variation.EulerLagrangeOn (chartLagrangian F p) (chartAt E p ∘ γ) s u

/-- The actual intrinsic Hamilton contraction, on the original time
interval and with the existing global derivative Legendre lift. -/
def IntrinsicHamiltonOn (F : TangentBundle I M → ℝ) (γ : ℝ → M) (a b : ℝ) : Prop :=
  ∀ t ∈ Ioo a b, ∀ u : TangentSpace IC (legendreLift F γ t),
    Form.eval₂ canonicalCotangentForm (legendreLift F γ t)
      (mfderiv R IC (legendreLift F γ) t (show ℝ from 1)) u =
    mfderiv IC R (legendreHamiltonian F) (legendreLift F γ t) u

/-- Genuine global localization when the quantified charts belong to
the native atlas. Both sides use original derivatives and paths. -/
theorem eulerLagrangeOnNativeAtlas_iff_intrinsicHamiltonOn [FiniteDimensional ℝ E]
    (F : TangentBundle I M → ℝ) (γ : ℝ → M) {a b : ℝ}
    (hF : ContMDiff IT R ∞ F) (hγ : ContMDiffOn R I ∞ γ (Icc a b))
    (hfiber : ∀ q : M, Legendre.HessianPositive (fiberLagrangian F q))
    (hS : ∀ q : M, Legendre.stabilitySet (fiberLagrangian F q) = univ) :
    EulerLagrangeOnNativeAtlas F γ a b ↔ IntrinsicHamiltonOn F γ a b := by
  constructor
  · intro h t ht u
    have hc := (hγ t ⟨ht.1.le, ht.2.le⟩).continuousWithinAt.continuousAt
      (Icc_mem_nhds ht.1 ht.2)
    obtain ⟨s, r, hs, hr, htr, hm⟩ :=
      exists_closed_interval_mapsTo_chart γ (γ t) ht hc (mem_chart_source E (γ t))
    have hab : s < r := htr.1.trans htr.2
    have hsub := hγ.mono (Icc_subset_Icc hs hr)
    exact (nativeHamilton_iff_eulerLagrangeOn_chart F (γ t) γ hF hfiber hS hab hsub hm).2
      (h (γ t) s r hs hr hab hm) t htr u
  · intro H p s u hs hu hsu hm
    have hsub := hγ.mono (Icc_subset_Icc hs hu)
    apply (nativeHamilton_iff_eulerLagrangeOn_chart F p γ hF hfiber hS hsu hsub hm).1
    intro t ht v
    exact H t ⟨lt_of_le_of_lt hs ht.1, lt_of_lt_of_le ht.2 hu⟩ v

/-- Exact forward direction of the existing theorem carrier, whose
Euler–Lagrange predicate quantifies over all smooth compatible charts. -/
theorem intrinsicHamiltonOn_of_eulerLagrangeOnAllCharts [FiniteDimensional ℝ E]
    (F : TangentBundle I M → ℝ) (γ : ℝ → M) {a b : ℝ}
    (hF : ContMDiff IT R ∞ F) (hγ : ContMDiff R I ∞ γ)
    (hfiber : ∀ q : M, Legendre.HessianPositive (fiberLagrangian F q))
    (hS : ∀ q : M, Legendre.stabilitySet (fiberLagrangian F q) = univ)
    (h : ∀ (c : OpenPartialHomeomorph M E) (s t : ℝ),
      ContMDiffOn I I ∞ c c.source → ContMDiffOn I I ∞ c.symm c.target →
      a ≤ s → t ≤ b → s < t → MapsTo γ (Icc s t) c.source →
      Variation.EulerLagrangeOn (lagrangianInChart F c) (fun τ ↦ c (γ τ)) s t) :
    IntrinsicHamiltonOn F γ a b := by
  apply (eulerLagrangeOnNativeAtlas_iff_intrinsicHamiltonOn F γ hF hγ.contMDiffOn hfiber hS).1
  intro p s t hs ht hst hsrc
  exact h (chartAt E p) s t contMDiffOn_chart contMDiffOn_chart_symm hs ht hst hsrc

#print axioms intrinsicHamiltonOn_of_eulerLagrangeOnAllCharts
#print axioms exists_closed_interval_mapsTo_chart
#print axioms eulerLagrangeOnNativeAtlas_iff_intrinsicHamiltonOn
end CannasHarness.Smooth.Ch20Bundle
