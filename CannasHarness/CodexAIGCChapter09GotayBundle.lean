import CannasHarness.CodexAIGCChapter09EmbeddingTypes
import Mathlib.Geometry.Manifold.VectorBundle.Hom

/-!
# Precise bundle model statements for Gotay's theorem
Cannas da Silva, §9.2, printed p.53, PDF p.61 b002.
-/

set_option autoImplicit false
set_option warningAsError true

noncomputable section

open scoped ContDiff Manifold
open Bundle Set TopologicalSpace

namespace CannasHarness.Smooth.Ch09EmbeddingTypes

variable {F N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ,F) ∞ N]

abbrev KernelFiber (α : Form F N 2) (p : N) := ↥(characteristicFiber α p)
abbrev KernelModel (k : ℕ) := EuclideanSpace ℝ (Fin k)
abbrev KernelTotal (α : Form F N 2) (k : ℕ) :=
  Bundle.TotalSpace (KernelModel k) (KernelFiber α)

abbrev KernelDualFiber (α : Form F N 2) (p : N) :=
  KernelFiber α p →L[ℝ] Bundle.Trivial N ℝ p

abbrev KernelDualTotal (α : Form F N 2) (k : ℕ) :=
  Bundle.TotalSpace (KernelModel k →L[ℝ] ℝ) (KernelDualFiber α)

abbrev KernelDualTotalModel (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] (k : ℕ) :=
  F × (KernelModel k →L[ℝ] ℝ)

/-- The literal bundle inclusion, with no separately supplied choice of map. -/
def kernelInclusion (α : Form F N 2) (k : ℕ) :
    KernelTotal α k → TangentBundle 𝓘(ℝ,F) N :=
  fun z ↦ ⟨z.proj, z.snd.val⟩

/-- Smooth structure data for the *actual* kernel fibers. The embedding
condition pins their total topology to the subspace topology of the tangent
bundle. There is no symplectic-form or neighborhood hypothesis in these data. -/
structure CharacteristicKernelBundle (α : Form F N 2) (k : ℕ) where
  topology : TopologicalSpace (KernelTotal α k)
  fiberBundle : letI := topology; FiberBundle (KernelModel k) (KernelFiber α)
  vectorBundle : letI := topology; letI := fiberBundle
    VectorBundle ℝ (KernelModel k) (KernelFiber α)
  smoothBundle : letI := topology; letI := fiberBundle; letI := vectorBundle
    ContMDiffVectorBundle ∞ (KernelModel k) (KernelFiber α) 𝓘(ℝ,F)
  inclusion_embedding : letI := topology
    Topology.IsEmbedding (kernelInclusion α k)
  inclusion_smooth : letI := topology; letI := fiberBundle
    ContMDiff (𝓘(ℝ,F).prod 𝓘(ℝ,KernelModel k)) (𝓘(ℝ,F).prod 𝓘(ℝ,F)) ∞ (kernelInclusion α k)

/-- The still-open constant-rank kernel-bundle existence statement. This
does not yet assert any local model, symplectic form, or neighborhood
equivalence for the embedding theorem. -/
def characteristicKernelBundleExistenceStatement (α : Form F N 2) : Prop :=
  IsPresymplectic α → ∃ k : ℕ, Nonempty (CharacteristicKernelBundle α k)

/-- The literal zero section of the continuous dual of the characteristic
bundle, given by the zero functional in each kernel dual. -/
def kernelDualZero (α : Form F N 2) (k : ℕ) (p : N) : KernelDualTotal α k :=
  ⟨p, 0⟩

section Instances

variable (α : Form F N 2) (k : ℕ)
  [TopologicalSpace (KernelTotal α k)]
  [FiberBundle (KernelModel k) (KernelFiber α)] [VectorBundle ℝ (KernelModel k) (KernelFiber α)]
  [ContMDiffVectorBundle ∞ (KernelModel k) (KernelFiber α) 𝓘(ℝ,F)]

omit [IsManifold 𝓘(ℝ,F) ∞ N] in
/-- The dual is the induced Mathlib smooth Hom bundle of the actual kernel
bundle to the trivial real line bundle, not a separately chosen ambient. -/
theorem kernelDual_contMDiffVectorBundle :
    ContMDiffVectorBundle ∞ (KernelModel k →L[ℝ] ℝ) (KernelDualFiber α) 𝓘(ℝ,F) :=
  inferInstance

local instance kernelDual_chartedSpace :
    ChartedSpace (KernelDualTotalModel F k) (KernelDualTotal α k) := by
  change ChartedSpace (ModelProd F (KernelModel k →L[ℝ] ℝ)) (KernelDualTotal α k)
  infer_instance

theorem kernelDual_isManifold :
    IsManifold 𝓘(ℝ,KernelDualTotalModel F k) ∞ (KernelDualTotal α k) := by
  rw [modelWithCornersSelf_prod]
  exact Bundle.TotalSpace.isManifold (IB := 𝓘(ℝ,F))
    (F := KernelModel k →L[ℝ] ℝ) (E := KernelDualFiber α)

attribute [local instance] kernelDual_isManifold

omit [IsManifold 𝓘(ℝ,F) ∞ N] [ContMDiffVectorBundle ∞ (KernelModel k) (KernelFiber α) 𝓘(ℝ,F)] in
/-- The vertical zero functional yields the genuine smooth zero section
of the induced kernel-dual bundle. -/
theorem kernelDualZero_contMDiff :
    ContMDiff 𝓘(ℝ,F) 𝓘(ℝ,KernelDualTotalModel F k) ∞ (kernelDualZero α k) := by
  intro p
  rw [modelWithCornersSelf_prod]
  refine (contMDiffAt_hom_bundle (IB := 𝓘(ℝ,F)) (IM := 𝓘(ℝ,F)) (n := ∞)
    (kernelDualZero α k) (x₀ := p)).mpr ⟨contMDiffAt_id, ?_⟩
  change ContMDiffAt 𝓘(ℝ,F) 𝓘(ℝ,KernelModel k →L[ℝ] ℝ) ∞
    (fun x ↦ ContinuousLinearMap.inCoordinates (KernelModel k) (KernelFiber α)
      ℝ (Bundle.Trivial N ℝ) p x p x (0 : KernelDualFiber α x)) p
  simpa [ContinuousLinearMap.inCoordinates] using
    (contMDiffAt_const : ContMDiffAt 𝓘(ℝ,F) 𝓘(ℝ,KernelModel k →L[ℝ] ℝ) ∞
      (fun _ : N ↦ (0 : KernelModel k →L[ℝ] ℝ)) p)

variable [FiniteDimensional ℝ F]

/-- A solution on an **open neighborhood of the literal zero section in the
characteristic dual total space**. Only the smooth kernel bundle was supplied;
the symplectic form and coisotropic zero-section are part of the conclusion. -/
structure GotayNeighborhood where
  domain : Opens (KernelDualTotal α k)
  containsZero : ∀ p : N, kernelDualZero α k p ∈ domain
  form : SymplecticForm (KernelDualTotalModel F k) domain
  zero_isCoisotropic : IsCoisotropicEmbedding α
    (fun p : N ↦ (⟨kernelDualZero α k p, containsZero p⟩ : domain)) form

/-- Source-mapped existence proposition, not a proof of Gotay's theorem. -/
def gotayModelExistenceStatement : Prop :=
  IsPresymplectic α → Nonempty (GotayNeighborhood α k)

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

/-- Exact cross-ambient version of local equivalence to the characteristic-dual
model. The map is on open neighborhoods and preserves the native two-forms. -/
def LocallyEquivalentToGotayModel (g : GotayNeighborhood α k) (i : N → M)
    (w : SymplecticForm E M) : Prop :=
  let z : N → g.domain := fun p ↦ ⟨kernelDualZero α k p, g.containsZero p⟩
  ∃ e : OpenPartialHomeomorph M g.domain,
    range i ⊆ e.source ∧ range z ⊆ e.target ∧
    (∀ p : N, e (i p) = z p) ∧
    ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,KernelDualTotalModel F k) ∞ e e.source ∧
    ContMDiffOn 𝓘(ℝ,KernelDualTotalModel F k) 𝓘(ℝ,E) ∞ e.symm e.target ∧
    ∀ p ∈ e.source, (Form.pullback (E := E) e g.form.form : Form E M 2) p = w.form p

/-- Source-mapped uniqueness proposition, not a proof. The model is restricted
by its exact dual total space and the preceding coisotropic zero section. -/
def gotayModelUniquenessStatement (i : N → M) (w : SymplecticForm E M) : Prop :=
  IsCoisotropicEmbedding α i w →
    ∀ g : GotayNeighborhood α k, LocallyEquivalentToGotayModel α k g i w

end Instances

section Combined

variable [FiniteDimensional ℝ F]

/-- An actual kernel bundle interfaces with its own induced continuous
dual; the open symplectic neighborhood is still to be constructed. -/
def HasGotayNeighborhood (α : Form F N 2) (k : ℕ)
    (b : CharacteristicKernelBundle α k) : Prop :=
  letI := b.topology
  letI := b.fiberBundle
  letI := b.vectorBundle
  letI := b.smoothBundle
  Nonempty (GotayNeighborhood α k)

/-- Complete literal existence proposition, including construction of the
kernel bundle as a subbundle of the tangent bundle rather than supposing a
smooth ambient space that already carries a solution. -/
def gotayLiteralExistenceStatement (α : Form F N 2) : Prop :=
  IsPresymplectic α →
    ∃ (k : ℕ) (b : CharacteristicKernelBundle α k), HasGotayNeighborhood α k b

end Combined

end CannasHarness.Smooth.Ch09EmbeddingTypes
