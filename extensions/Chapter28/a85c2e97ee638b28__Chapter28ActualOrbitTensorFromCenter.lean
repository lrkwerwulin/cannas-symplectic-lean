import CannasHarness.CodexAIGCChapter01Manifold
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Geometry.Manifold.Algebra.LieGroup

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
noncomputable section
open Set Filter Function
open scoped Topology Manifold ContDiff
namespace CannasHarness.Chapter28ActualOrbitTensorFromCenter
open CannasHarness.Smooth

section Transport
variable {D E F X M N : Type}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace X] [ChartedSpace D X]
  [TopologicalSpace M] [ChartedSpace E M]
  [TopologicalSpace N] [ChartedSpace F N]
local notation "Iₓ" => 𝓘(ℝ,D)
local notation "Iₘ" => 𝓘(ℝ,E)
local notation "Iₙ" => 𝓘(ℝ,F)

/-- The actual full two-tensor read from a native partial chart.
Both vectors are arbitrary ambient tangent directions. -/
def actualChartTensor (e : PartialDiffeomorph Iₓ Iₘ X M ∞) (η : Form E M 2)
    (p : X) (u v : D) : ℝ :=
  let d : D→L[ℝ]E := mfderiv Iₓ Iₘ (e:X→M) p
  Form.eval₂ η (e p) (d u) (d v)

/-- Exact transport of a native chart's entire ambient tensor
along a genuine smooth source diffeomorphism. The chart equation
only holds on its true open source; the derivative is obtained by
germ equality there, not by a global extension. -/
theorem actualChartTensor_transport
    (e : PartialDiffeomorph Iₓ Iₘ X M ∞) (η : Form E M 2)
    (σ : Diffeomorph Iₓ Iₓ X X ∞) (a : M→M) (ha : ContMDiff Iₘ Iₘ ∞ a)
    (hEq : ∀x∈e.source,e (σ x)=a (e x))
    (hInv : ∀ (x : M)(u v : E),
      let A : E→L[ℝ]E := mfderiv Iₘ Iₘ a x
      Form.eval₂ η (a x) (A u) (A v)=Form.eval₂ η x u v)
    (p : X) (hp : p∈e.source) (hq : σ p∈e.source) (u v : D) :
    let S : D→L[ℝ]D := mfderiv Iₓ Iₓ (σ:X→X) p
    actualChartTensor e η (σ p) (S u) (S v)=actualChartTensor e η p u v := by
  let S : D→L[ℝ]D := mfderiv Iₓ Iₓ (σ:X→X) p
  let d₀ : D→L[ℝ]E := mfderiv Iₓ Iₘ (e:X→M) p
  let d₁ : D→L[ℝ]E := mfderiv Iₓ Iₘ (e:X→M) (σ p)
  let A : E→L[ℝ]E := mfderiv Iₘ Iₘ a (e p)
  have hd₀ := (e.contMDiffOn_toFun.contMDiffAt (e.open_source.mem_nhds hp)).mdifferentiableAt
    (by simp : (∞:ℕ∞ω)≠0)
  have hd₁ := (e.contMDiffOn_toFun.contMDiffAt (e.open_source.mem_nhds hq)).mdifferentiableAt
    (by simp : (∞:ℕ∞ω)≠0)
  have hσ := σ.contMDiff.mdifferentiableAt (x:=p) (by simp)
  have hdA := ha.mdifferentiableAt (x:=e p) (by simp)
  have hgerm : ((e:X→M) ∘ (σ:X→X)) =ᶠ[𝓝 p] a ∘ (e:X→M) := by
    filter_upwards [e.open_source.mem_nhds hp] with x hx
    exact hEq x hx
  have hg : (mfderiv Iₓ Iₘ ((e:X→M) ∘ (σ:X→X)) p : D→L[ℝ]E)=
      mfderiv Iₓ Iₘ (a ∘ (e:X→M)) p :=
    Filter.EventuallyEq.mfderiv_eq (I:=Iₓ) (I':=Iₘ) hgerm
  have hD : d₁.comp S=A.comp d₀ :=
    (mfderiv_comp p hd₁ hσ).symm.trans (hg.trans (mfderiv_comp p hdA hd₀))
  have hu := congrArg (fun B:D→L[ℝ]E↦B u) hD
  have hv := congrArg (fun B:D→L[ℝ]E↦B v) hD
  change d₁ (S u)=A (d₀ u) at hu
  change d₁ (S v)=A (d₀ v) at hv
  change Form.eval₂ η (e (σ p)) (d₁ (S u)) (d₁ (S v))=
    Form.eval₂ η (e p) (d₀ u) (d₀ v)
  rw [hEq p hp,hu,hv]
  exact hInv (e p) _ _

/-- Two actual equivariant native charts whose tensors agree at
one point have equal entire ambient tensors at its transported
point. Surjectivity of the chart-coordinate jet is constructed
from the actual smooth inverse of the source transformation. -/
theorem actualTwoChartTensor_eq_transported
    (e₀ : PartialDiffeomorph Iₓ Iₘ X M ∞) (e₁ : PartialDiffeomorph Iₓ Iₙ X N ∞)
    (ω₀ : Form E M 2) (ω₁ : Form F N 2)
    (σ : Diffeomorph Iₓ Iₓ X X ∞) (a₀ : M→M) (a₁ : N→N)
    (ha₀ : ContMDiff Iₘ Iₘ ∞ a₀) (ha₁ : ContMDiff Iₙ Iₙ ∞ a₁)
    (hEq₀ : ∀x∈e₀.source,e₀ (σ x)=a₀ (e₀ x))
    (hEq₁ : ∀x∈e₁.source,e₁ (σ x)=a₁ (e₁ x))
    (hInv₀ : ∀ (x : M)(u v : E),
      let A : E→L[ℝ]E := mfderiv Iₘ Iₘ a₀ x
      Form.eval₂ ω₀ (a₀ x) (A u) (A v)=Form.eval₂ ω₀ x u v)
    (hInv₁ : ∀ (x : N)(u v : F),
      let A : F→L[ℝ]F := mfderiv Iₙ Iₙ a₁ x
      Form.eval₂ ω₁ (a₁ x) (A u) (A v)=Form.eval₂ ω₁ x u v)
    (p : X) (hp : p∈e₀.source∩e₁.source) (hq : σ p∈e₀.source∩e₁.source)
    (hBase : ∀u v:D,actualChartTensor e₁ ω₁ p u v=actualChartTensor e₀ ω₀ p u v) :
    ∀u v:D,actualChartTensor e₁ ω₁ (σ p) u v=actualChartTensor e₀ ω₀ (σ p) u v := by
  intro u v
  let R : D≃L[ℝ]D := σ.mfderivToContinuousLinearEquiv (by simp : (∞:ℕ∞ω)≠0) p
  obtain ⟨u',rfl⟩ := R.surjective u
  obtain ⟨v',rfl⟩ := R.surjective v
  exact (actualChartTensor_transport e₁ ω₁ σ a₁ ha₁ hEq₁ hInv₁ p hp.2 hq.2 u' v').trans
    ((hBase u' v').trans
      (actualChartTensor_transport e₀ ω₀ σ a₀ ha₀ hEq₀ hInv₀ p hp.1 hq.1 u' v').symm)

end Transport

section LiteralProduct
variable {D Y E F L M N : Type}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [Group L] [TopologicalSpace L] [ChartedSpace D L] [LieGroup 𝓘(ℝ,D) ∞ L]
  [TopologicalSpace M] [ChartedSpace E M]
  [TopologicalSpace N] [ChartedSpace F N]
local notation "Iₗ" => 𝓘(ℝ,D)
local notation "Iᵧ" => 𝓘(ℝ,Y)
local notation "Iₓ" => 𝓘(ℝ,D×Y)
local notation "Iₘ" => 𝓘(ℝ,E)
local notation "Iₙ" => 𝓘(ℝ,F)

local instance markedProductCharts : ChartedSpace (D×Y) (L×Y) := prodChartedSpace D L Y Y

local instance markedProductManifold : IsManifold Iₓ ∞ (L×Y) := by
  rw [modelWithCornersSelf_prod]
  exact IsManifold.prod (I:=Iₗ) (I':=Iᵧ) (n:=∞) L Y

/-- Actual marked product translation with its genuine native
inverse. The slice is unchanged; no additional derivative
surjectivity witness is an input. -/
def actualMarkedCenterTranslation (g : L) : Diffeomorph Iₓ Iₓ (L×Y) (L×Y) ∞ := by
  refine ⟨⟨fun z↦(g*z.1,z.2),fun z↦(g⁻¹*z.1,z.2),?_,?_⟩,?_,?_⟩
  · intro z
    exact Prod.ext (inv_mul_cancel_left g z.1) rfl
  · intro z
    exact Prod.ext (mul_inv_cancel_left g z.1) rfl
  · rw [modelWithCornersSelf_prod]
    exact (contMDiff_const.mul contMDiff_fst).prodMk contMDiff_snd
  · rw [modelWithCornersSelf_prod]
    exact (contMDiff_const.mul contMDiff_fst).prodMk contMDiff_snd

/-- In the marked product tube used by the original-to-book
relative Moser comparison, one true full tangent equality over
the identity center suffices for every point of the entire zero
orbit. Both original forms and chart derivatives are preserved
in the conclusion, including transverse directions. -/
theorem actualMarkedWholeOrbitTensor_of_identityCenter
    (e₀ : PartialDiffeomorph Iₓ Iₘ (L×Y) M ∞)
    (e₁ : PartialDiffeomorph Iₓ Iₙ (L×Y) N ∞)
    (ω₀ : Form E M 2) (ω₁ : Form F N 2)
    (a₀ : L→M→M) (a₁ : L→N→N)
    (ha₀ : ∀g,ContMDiff Iₘ Iₘ ∞ (a₀ g)) (ha₁ : ∀g,ContMDiff Iₙ Iₙ ∞ (a₁ g))
    (hAxis : ∀g:L,(g,(0:Y))∈e₀.source∩e₁.source)
    (hEq₀ : ∀g (x:L×Y),x∈e₀.source→e₀ (g*x.1,x.2)=a₀ g (e₀ x))
    (hEq₁ : ∀g (x:L×Y),x∈e₁.source→e₁ (g*x.1,x.2)=a₁ g (e₁ x))
    (hInv₀ : ∀g (x : M)(u v : E),
      let A : E→L[ℝ]E := mfderiv Iₘ Iₘ (a₀ g) x
      Form.eval₂ ω₀ (a₀ g x) (A u) (A v)=Form.eval₂ ω₀ x u v)
    (hInv₁ : ∀g (x : N)(u v : F),
      let A : F→L[ℝ]F := mfderiv Iₙ Iₙ (a₁ g) x
      Form.eval₂ ω₁ (a₁ g x) (A u) (A v)=Form.eval₂ ω₁ x u v)
    (hBase : ∀u v:D×Y,actualChartTensor e₁ ω₁ ((1:L),(0:Y)) u v=
      actualChartTensor e₀ ω₀ ((1:L),(0:Y)) u v) :
    ∀(g:L)(u v:D×Y),actualChartTensor e₁ ω₁ (g,(0:Y)) u v=
      actualChartTensor e₀ ω₀ (g,(0:Y)) u v := by
  intro g
  let σ := actualMarkedCenterTranslation (D:=D) (Y:=Y) g
  have hσ : σ ((1:L),(0:Y))=(g,(0:Y)) := Prod.ext (mul_one _) rfl
  have hq : σ ((1:L),(0:Y))∈e₀.source∩e₁.source := hσ.symm ▸ hAxis g
  have h := actualTwoChartTensor_eq_transported e₀ e₁ ω₀ ω₁ σ (a₀ g) (a₁ g)
    (ha₀ g) (ha₁ g) (hEq₀ g) (hEq₁ g) (hInv₀ g) (hInv₁ g)
    ((1:L),(0:Y)) (hAxis 1) hq hBase
  simpa only [hσ] using h

end LiteralProduct

end CannasHarness.Chapter28ActualOrbitTensorFromCenter

