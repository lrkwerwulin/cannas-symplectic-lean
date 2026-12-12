import CannasHarness.Chapter03GraphLagrangianComplete
import CannasHarness.Chapter09WeinsteinCotangentOpen
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology Bundle
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch09WeinsteinDiagonalNeighborhood
open Ch03TwistedProductSymplectic Ch03GraphLagrangianComplete
open Ch09CanonicalZeroSection Ch09WeinsteinCotangentOpen Ch08NativeSymplecticPullback
section ActualInverse
variable {A B X Y : Type*}
  [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
  [TopologicalSpace X] [ChartedSpace A X] [IsManifold 𝓘(ℝ,A) ∞ X]
  [TopologicalSpace Y] [ChartedSpace B Y] [IsManifold 𝓘(ℝ,B) ∞ Y]

/-- Actual native inverse symplectic identity from true pullback
composition and true inverse identities, not a supplied inverse form. -/
theorem inverse_symplectic (w₀ : SymplecticForm A X) (w₁ : SymplecticForm B Y)
    (φ : X≃ₘ⟮𝓘(ℝ,A),𝓘(ℝ,B)⟯Y) (hφ : IsSymplectomorphism w₀ w₁ φ) :
    IsSymplectomorphism w₁ w₀ φ.symm := by
  funext y
  have h:=Ch09CotangentTubePullback.native_pullback_comp φ.symm φ w₁.form y
    (φ.symm.contMDiff.mdifferentiableAt (by simp)) (φ.contMDiff.mdifferentiableAt (by simp))
  have hA : Form.pullback (E := A) φ w₁.form=w₀.form:=hφ
  rw [hA] at h
  have heq : (φ : X→Y) ∘ φ.symm=id:=funext φ.apply_symm_apply
  rw [heq] at h
  rw [h]
  change (w₁.form y).compContinuousLinearMap (mfderiv 𝓘(ℝ,B) 𝓘(ℝ,B) id y)=w₁.form y
  rw [mfderiv_id]
  rfl
end ActualInverse

variable {E M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] [CompactSpace M]
local notation "IE" => 𝓘(ℝ,E)
local notation "IP" => 𝓘(ℝ,E×E)
local notation "IC" => 𝓘(ℝ,CotangentModel E)
local notation "C" => CotangentBundle E M
local instance productCharts : ChartedSpace (E×E) (M×M) := by
  change ChartedSpace (ModelProd E E) (M×M)
  infer_instance
local instance productManifold : IsManifold IP ∞ (M×M) := by
  rw [modelWithCornersSelf_prod]
  exact IsManifold.prod M M
local instance : IsManifold IC ∞ C:=Ch02Cotangent.cotangent_manifold

/-- The ACTUAL native diagonal Weinstein chart in original Chapter9.3:
canonical cotangent neighborhood is symplectomorphic to a true open
neighborhood of the WHOLE original diagonal in the actual twisted
product. Original zero maps to (p,p), with both true smooth inverses.
No diagonal Lagrangian, product form, tube or equivalence is given.
This is the printed application, not a claim of the later C1 chart
for ALL nearby symplectomorphisms or fixed-point Theorem9.6. -/
theorem original_diagonal_weinstein_neighborhood (w : SymplecticForm E M) :
    ∃ (U : TopologicalSpace.Opens C) (V : TopologicalSpace.Opens (M×M))
      (hz : ∀ p : M,zero p∈U) (_ : ∀ p : M,(p,p)∈V)
      (φ : U≃ₘ⟮IC,IP⟯V),
      (∀ p : M,(φ ⟨zero p,hz p⟩ : M×M)=(p,p)) ∧
      IsSymplectomorphism (restrict U (canonicalSymplectic (F := E) (N := M)))
        (restrict V (twistedSymplectic w w)) φ ∧
      (∀ q : U,φ.symm (φ q)=q) ∧ (∀ y : V,φ (φ.symm y)=y) := by
  let S : ClosedSubmanifold E M (E×E) (M×M):=
    graphSubmanifold (E := E) (F := E) (id : M→M) contMDiff_id
  have hLag : IsLagrangianSubmanifold (twistedSymplectic w w) S:=diagonal_lagrangian w
  obtain ⟨U,V,hz,hi,φ,hFix,hPB⟩:=weinstein_cotangent_symplectomorphism S (twistedSymplectic w w) hLag
  exact ⟨U,V,hz,hi,φ,hFix,hPB,φ.symm_apply_apply,φ.apply_symm_apply⟩

/-- Literal printed9.3-application direction: the genuine native
symplectomorphism FROM the original diagonal neighborhood TO the
canonical cotangent neighborhood sends (p,p) to original zero. -/
theorem original_diagonal_weinstein_inverse_chart (w : SymplecticForm E M) :
    ∃ (U : TopologicalSpace.Opens C) (V : TopologicalSpace.Opens (M×M))
      (_ : ∀ p : M,zero p∈U) (hd : ∀ p : M,(p,p)∈V)
      (ψ : V≃ₘ⟮IP,IC⟯U),
      (∀ p : M,(ψ ⟨(p,p),hd p⟩ : C)=zero p) ∧
      IsSymplectomorphism (restrict V (twistedSymplectic w w))
        (restrict U (canonicalSymplectic (F := E) (N := M))) ψ := by
  obtain ⟨U,V,hz,hd,φ,hFix,hPB,_,_⟩:=original_diagonal_weinstein_neighborhood w
  refine ⟨U,V,hz,hd,φ.symm,?_,inverse_symplectic _ _ φ hPB⟩
  intro p
  have h : φ ⟨zero p,hz p⟩=⟨(p,p),hd p⟩:=Subtype.ext (hFix p)
  have h':=congrArg φ.symm h
  rw [φ.symm_apply_apply] at h'
  exact congrArg Subtype.val h'.symm

#print axioms inverse_symplectic
#print axioms original_diagonal_weinstein_inverse_chart
#print axioms original_diagonal_weinstein_neighborhood
end CannasHarness.Smooth.Ch09WeinsteinDiagonalNeighborhood
