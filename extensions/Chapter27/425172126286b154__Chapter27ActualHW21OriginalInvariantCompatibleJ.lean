import CannasHarness.Chapter27ActualHW21NativeCompatibleJ
import CannasHarness.Chapter27ActualHW21CompactSeedMetric

/-!
# The compact native torus-invariant compatible J of Homework 21 (1)

The induced tensor is the actual smooth Riemannian metric
ω(u,Jv), not only a pointwise positivity assertion. The finite
cover seed removes any additional metric premise from the result.
A moment map is not needed beyond the symplectic-action hypothesis.
-/

set_option autoImplicit false
set_option warningAsError true
set_option quotPrecheck false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 90000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Bundle Filter Topology
open scoped Manifold ContDiff

namespace CannasHarness.Smooth.Ch27HW21NativePolar
open Ch06RiemannianCoordinates Ch27HW21InvariantMetric
open CannasHarness.Chapter29StandardCircleProductManifold

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IM" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)

omit [FiniteDimensional ℝ E] in
theorem hw21ChartInvD_mul_D (p : M) {y : E} (hy : y ∈ (extChartAt IM p).target) :
    hw21ChartInvD p y * hw21ChartD p y = 1 := by
  have h := mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt (I := IM) (x := p) hy
  rw [show range IM = (univ : Set E) from by simp,mfderivWithin_univ] at h
  exact h

/-- Literal Ω(·,J·) on the actual native fiber. -/
def hw21CompatibleTensor (w : Form E M 2) (J : M → Op E) (p : M) : LinearMap.BilinForm ℝ E :=
  (hw21GramBilin (hw21TangentFormFlat w p)).comp LinearMap.id (J p).toLinearMap

omit [FiniteDimensional ℝ E] [IsManifold IM ∞ M] in
theorem hw21CompatibleTensor_eval (w : Form E M 2) (J : M → Op E) (p : M) (u v : E) :
    hw21CompatibleTensor w J p u v = Form.eval₂ w p u (J p v) := by
  change hw21FormFlat (show NativeTwoForm E from w p) u (J p v) = _
  rw [hw21FormFlat_eval]
  rfl

/-- The metric evaluated on any true global smooth vector field
is smooth. The chart terms are the actual original pullbacks of
the initial Ω and J, evaluated in the manifold's own frames. -/
theorem hw21CompatibleTensor_smooth (w : Form E M 2) (hw : w.IsSmooth) (J : M → Op E)
    (hJ : ∀ p, ContDiffOn ℝ ∞ (hw21EndoInChart J p) (extChartAt IM p).target)
    (X : SmoothVectorField E M) :
    ContMDiff IM IR ∞ (fun q => hw21CompatibleTensor w J q (X.atPoint q) (X.atPoint q)) := by
  intro p
  let c := extChartAt IM p
  let e := trivializationAt E (TangentSpace IM) p
  let z : M → E := fun q => (e (⟨q,X.atPoint q⟩ : TangentBundle IM M)).2
  have hp : p ∈ e.baseSet := mem_chart_source E p
  have hz : ContMDiffAt IM IM ∞ z p := by
    have hn := (e.contMDiffOn_section_baseSet_iff (IB := IM) (n := ∞)).mp
      (show ContMDiffOn IM (IM).tangent ∞ (fun q => (⟨q,X.atPoint q⟩ : TangentBundle IM M)) e.baseSet
        from X.smooth.contMDiffOn)
    exact (hn p hp).contMDiffAt (e.open_baseSet.mem_nhds hp)
  have hc : ContMDiffAt IM IM ∞ c p := contMDiffAt_extChartAt
  have ht : c p ∈ c.target := mem_extChartAt_target p
  have hOpen : c.target ∈ 𝓝 (c p) := (isOpen_extChartAt_target p).mem_nhds ht
  have hW₀ : ContMDiffAt IM 𝓘(ℝ,Gram E) ∞ (hw21ChartForm w p) (c p) :=
    ((hw21ChartForm_contDiffOn w hw p (c p) ht).contDiffAt hOpen).contMDiffAt
  have hJ₀ : ContMDiffAt IM 𝓘(ℝ,Op E) ∞ (hw21EndoInChart J p) (c p) :=
    ((hJ p (c p) ht).contDiffAt hOpen).contMDiffAt
  have hs := ((hW₀.comp p hc).clm_apply hz).clm_apply ((hJ₀.comp p hc).clm_apply hz)
  apply hs.congr_of_eventuallyEq
  have hSource : c.source ∈ 𝓝 p := (isOpen_extChartAt_source (I := IM) p).mem_nhds (mem_extChartAt_source p)
  filter_upwards [hSource] with q hq
  let y := c q
  have hy : y ∈ c.target := c.map_source hq
  have hq' : q ∈ (chartAt E p).source := by simpa only [c,extChartAt_source] using hq
  have he : q ∈ e.baseSet := hq'
  have hBack : c.symm y = q := c.left_inv hq
  have hzD : z q = hw21ChartD p y (X.atPoint q) := by
    change (e (⟨q,X.atPoint q⟩ : TangentBundle IM M)).2 = _
    rw [← e.continuousLinearMapAt_apply_of_mem ℝ he, TangentBundle.continuousLinearMapAt_trivializationAt (I := IM) hq']
    change mfderiv IM IM c q (X.atPoint q) = mfderiv IM IM c (c.symm y) (X.atPoint q)
    rw [hBack]
  have hInv (v : E) : hw21ChartInvD p y (hw21ChartD p y v) = v :=
    DFunLike.congr_fun (hw21ChartInvD_mul_D p hy) v
  have hX : hw21ChartInvD p y (z q) = X.atPoint q := by rw [hzD,hInv]
  have hY : hw21ChartInvD p y (hw21EndoInChart J p y (z q)) = J q (X.atPoint q) := by
    change hw21ChartInvD p y (hw21ChartD p y (J (c.symm y) (hw21ChartInvD p y (z q)))) = _
    rw [hInv,hX,hBack]
  change hw21CompatibleTensor w J q (X.atPoint q) (X.atPoint q) =
    hw21ChartForm w p y (z q) (hw21EndoInChart J p y (z q))
  rw [hw21ChartForm_eval,hX,hY]
  change hw21CompatibleTensor w J q (X.atPoint q) (X.atPoint q) =
    hw21TangentFormFlat w (c.symm y) (X.atPoint q) (J q (X.atPoint q))
  rw [hBack]
  rfl

/-- The original smooth Riemannian metric induced by the signed form
and compatible tensor. -/
def hw21InducedCompatibleMetric (w : Form E M 2) (hw : w.IsSmooth) (J : M → Op E)
    (hJ : ∀ p, ContDiffOn ℝ ∞ (hw21EndoInChart J p) (extChartAt IM p).target)
    (hSym : ∀ (p : M) (u v : E), Form.eval₂ w p u (J p v) = Form.eval₂ w p v (J p u))
    (hPos : ∀ (p : M) (u : E), u ≠ 0 → 0 < Form.eval₂ w p u (J p u)) :
    SmoothRiemannianMetric E M where
  metric p := show PositiveInnerProduct E from
    ⟨hw21CompatibleTensor w J p,
      fun u v => by simpa only [hw21CompatibleTensor_eval] using hSym p u v,
      fun u hu => by simpa only [hw21CompatibleTensor_eval] using hPos p u hu⟩
  smooth := hw21CompatibleTensor_smooth w hw J hJ

variable [T2Space M] [CompactSpace M] {K : Type} [Fintype K]
local notation "T" => (K → Circle)
local notation "D" => CircleProductModel K
local instance hw21OriginalAtlas : ChartedSpace D T := standardCircleProductChartedSpace K

/-- The literal invariant compatible almost complex existence requested
in Homework 21 (1). Works for any symplectic torus action, in particular
a Hamiltonian action, and assumes no preexisting Riemannian metric. -/
theorem hw21OriginalInvariantCompatibleJ (ψ : SmoothAction D T E M)
    (w : SymplecticForm E M) (hψ : ψ.IsSymplectic w) :
    ∃ (J : (p : M) → TangentSpace IM p →L[ℝ] TangentSpace IM p)
      (g : SmoothRiemannianMetric E M),
      (∀ p : M, ContDiffOn ℝ ∞ (hw21EndoInChart (fun q => show Op E from J q) p)
        (extChartAt IM p).target) ∧
      (∀ p : M, ∀ u : E, J p (J p u) = -u) ∧
      (∀ p : M, ∀ u v : E, (g.metric p).bilinear u v = Form.eval₂ w.form p u (J p v)) ∧
      ∀ (h : T) (p : M) (u : E),
        J (ψ.action h p) (mfderiv IM IM (ψ.action h) p u) = mfderiv IM IM (ψ.action h) p (J p u) := by
  obtain ⟨seed⟩ := hw21CompactSeedMetric_exists (E := E) (M := M)
  obtain ⟨J,hJ,hJJ,hSym,hPos,hEquiv⟩ := hw21InvariantCompatibleJ_of_seed ψ w hψ seed
  let g := hw21InducedCompatibleMetric w.form w.isSymplectic.1 (fun p => show Op E from J p) hJ hSym hPos
  exact ⟨J,g,hJ,hJJ,hw21CompatibleTensor_eval w.form (fun p => show Op E from J p),hEquiv⟩

#print axioms hw21CompatibleTensor_eval
#print axioms hw21CompatibleTensor_smooth
#print axioms hw21OriginalInvariantCompatibleJ
end CannasHarness.Smooth.Ch27HW21NativePolar
