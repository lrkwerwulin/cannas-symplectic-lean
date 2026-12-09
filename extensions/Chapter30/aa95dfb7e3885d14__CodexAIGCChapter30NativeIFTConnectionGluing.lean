import CannasHarness.CodexAIGCChapter30NativeIFTWeightedCutoffFamily
import CannasHarness.CodexAIGCChapter30NativeWeightedConnectionGluing

/-! Genuine normalized moving connection matching on arbitrary
computed weighted IFT charts and on their open invariant model balls. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 6500000

noncomputable section
open scoped ContDiff Manifold BigOperators Topology
open Module Set Filter Metric
open CannasHarness.Smooth.Ch30CartanPrincipal
open CannasHarness.Smooth.NativeHigherWeight
open CannasHarness.Smooth.NativeCutoffStokes

namespace CannasHarness.Smooth.NativeCartanExcision
open NativePositiveWeightedIFTChart

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [T2Space M] {a : NativeCircleAction E M} {q : M}
  {m : ℕ} {b₀ : Basis (Fin (m+1) × Fin 2) ℝ E}

omit [T2Space M] [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem iftWeightedBump_invariant (C : NativePositiveWeightedIFTChart a q b₀)
    (ε : ℝ) (g : Circle) (x : M) :
    iftWeightedBump C ε (a.act g x) = iftWeightedBump C ε x := by
  by_cases hx : x ∈ C.chart.source
  · rw [iftWeightedBump_in C ε (C.stable_source g x hx),iftWeightedBump_in C ε hx,
      C.equivariant g x hx]
    unfold flatWeightedShellCutoff squaredRadialCutoff
    rw [blockRotate_norm_sq]
  · have hx' : a.act g x ∉ C.chart.source := by
      intro h
      have H := C.stable_source g⁻¹ (a.act g x) h
      rw [a.mul,inv_mul_cancel,a.unit] at H
      exact hx H
    rw [iftWeightedBump_off C ε hx',iftWeightedBump_off C ε hx]

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem iftWeightedMovingBump_support (C : NativePositiveWeightedIFTChart a q b₀)
    {ε : ℝ} (hε : 0 < ε)
    (hball : closedBall (0 : Model (m+1)) (2*ε) ⊆ C.chart.target) :
    tsupport (fun x : a.movingLocus => iftWeightedBump C ε x.val) ⊆ C.movingDomain := by
  let K : Set M := iftWeightedCore C ε
  let i : a.movingLocus → M := Subtype.val
  have hc : IsClosed (i ⁻¹' K) :=
    (iftWeightedCore_compact C hball).isClosed.preimage continuous_subtype_val
  have hb : Function.support (fun x : a.movingLocus => iftWeightedBump C ε x.val) ⊆ i ⁻¹' K := by
    intro x hx
    by_contra hn
    exact hx (iftWeightedBump_zero_off_core C hε hn)
  exact (closure_minimal hb hc).trans fun _ hx => iftWeightedCore_subset C hball hx

/-- The connection patch is the genuine weighted angular pullback on
an actual invariant open subset of the original moving manifold. -/
def iftWeightedConnectionPatch (C : NativePositiveWeightedIFTChart a q b₀)
    {ε : ℝ} (hε : 0 < ε)
    (hball : closedBall (0 : Model (m+1)) (2*ε) ⊆ C.chart.target) :
    NativeConnectionPatch a.movingAction where
  domain := C.movingDomain
  stable := C.movingDomain_stable
  connection := C.movingConnection
  weight := fun x => iftWeightedBump C ε x.val
  smooth := (iftWeightedBump_smooth C hε hball).comp contMDiff_subtype_val
  invariant := fun g x => iftWeightedBump_invariant C ε g x.val
  support := iftWeightedMovingBump_support C hε hball

variable {ι : Type*} [Fintype ι] {p : ι → M}

/-- Produce one true normalized connection on the moving locus whose
restriction and curvature agree with each genuine model near its
center. The actual local model must not be identified with chartAt. -/
theorem iftWeightedConnections_glued
    (C : ∀ i, NativePositiveWeightedIFTChart a (p i) b₀)
    (hdisj : Pairwise (fun i j => Disjoint (C i).chart.source (C j).chart.source))
    (θ₀ : NativeCircleConnection a.movingAction) (ε : ι → ℝ) (hε : ∀ i, 0 < ε i)
    (hball : ∀ i, closedBall (0 : Model (m+1)) (2*(ε i)) ⊆ (C i).chart.target) :
    ∃ θ : NativeCircleConnection a.movingAction,
      ∀ i (x : (C i).movingDomain), ‖((C i).movingTarget x).val‖ < ε i →
        (Form.pullback (E := E) (Subtype.val : (C i).movingDomain → a.movingLocus)
          θ.oneForm) x = (C i).movingConnection.oneForm x ∧
        (Form.pullback (E := E) (Subtype.val : (C i).movingDomain → a.movingLocus)
          θ.oneForm.exteriorDerivative) x = (C i).movingConnection.oneForm.exteriorDerivative x := by
  classical
  let patch : ι → NativeConnectionPatch a.movingAction := fun i =>
    iftWeightedConnectionPatch (C i) (hε i) (hball i)
  let θ := blendNativeConnections θ₀ patch
  refine ⟨θ,fun i x hx => ?_⟩
  let W := (C i).movingDomain
  let j : W → a.movingLocus := Subtype.val
  let L := (C i).movingConnection.oneForm
  let G := Form.pullback (E := E) j θ.oneForm
  have hg (z : W) (hz : ‖((C i).movingTarget z).val‖ ≤ ε i) : G z = L z := by
    change Form.pullback (E := E) j θ.oneForm z = L z
    rw [nativeOpenPullback_eval]
    have h1 : (patch i).weight z.val = 1 := by
      change iftWeightedBump (C i) (ε i) z.val.val = 1
      change ‖(C i).chart z.val.val‖ ≤ ε i at hz
      rw [iftWeightedBump_in (C i) _ z.property,flatWeightedShellCutoff_zero (hε i) _ hz,sub_zero]
    have hD (k : ι) (hk : k ≠ i) : z.val ∉ (patch k).domain := by
      intro hz'
      exact Set.disjoint_left.mp (hdisj hk) (show z.val.val ∈ (C k).chart.source from hz') z.property
    exact blendNativeConnections_agrees θ₀ patch i z h1 hD
  refine ⟨hg x hx.le,?_⟩
  let Q : TopologicalSpace.Opens W :=
    ⟨{z | ‖((C i).movingTarget z).val‖ < ε i},
      isOpen_lt
        (continuous_norm.comp (continuous_subtype_val.comp (C i).movingTarget_smooth.continuous))
        continuous_const⟩
  have hj : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ j := contMDiff_subtype_val
  have hG : G.IsSmooth := nativePullback_isSmooth θ.oneForm θ.smooth hj
  have hL : L.IsSmooth := (C i).movingConnection.smooth
  have hd := nativeExteriorDerivative_eqOn_open Q hG hL
    (fun y hy => hg y (show ‖((C i).movingTarget y).val‖ ≤ ε i from (show _ < _ from hy).le))
    x hx
  have hP := nativeExteriorDerivative_pullback θ.oneForm θ.smooth hj
  exact (congrFun hP x).symm.trans hd

end CannasHarness.Smooth.NativeCartanExcision
