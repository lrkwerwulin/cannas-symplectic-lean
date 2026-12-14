import CannasHarness.Chapter30ActualMarkedHaarAverageCovariance
import CannasHarness.Chapter30ActualCoisotropicStabilizerFirstJet

/-! For the literal whole-group moving-base conjugation integrand,
the original equivariant embeddings give genuine tangent functoriality.
The input mixed constraints are transported using actual ambient
form pullback invariance, not an extra linear-representation premise. -/
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000

noncomputable section
open Set Function Bundle Topology
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30ActualMarkedBundles
open CannasHarness.Smooth.Ch30ActualFixedFibreJet

variable {D G W Z E M F N : Type*} [Group G]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [TopologicalSpace G] [ChartedSpace D G]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [TopologicalSpace Z] [ChartedSpace W Z]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace N] [ChartedSpace F N]
local notation "IZ" => 𝓘(ℝ,W)
local notation "IM" => 𝓘(ℝ,E)
local notation "IN" => 𝓘(ℝ,F)

omit [Group G] in
/-- The derivative of the actual original marked smooth map. -/
def actualMarkedEmbeddingJet (i : C^∞⟮IZ,Z;IM,M⟯) (z : Z) : W→L[ℝ]E :=
  mfderiv IZ IM i z

/-- Tangent functoriality at the moving base a(g,z), not just on
a fixed-point stabilizer. -/
theorem actual_markedEmbeddingJet_natural
    (a : SmoothAction D G W Z) (b : SmoothAction D G E M)
    (i : C^∞⟮IZ,Z;IM,M⟯) (he : ∀ g z, i (a.action g z) = b.action g (i z))
    (g : G) (z : Z) (w : W) :
    actualMarkedSpatialActionJet b i g z (actualMarkedEmbeddingJet i z w) =
      actualMarkedEmbeddingJet i (a.action g z) ((mfderiv IZ IZ (a.action g) z : W→L[ℝ]W) w) := by
  have ha : ContMDiff IZ IZ ∞ (a.action g) :=
    a.smooth.comp (contMDiff_const.prodMk contMDiff_id)
  have hb : ContMDiff IM IM ∞ (b.action g) :=
    b.smooth.comp (contMDiff_const.prodMk contMDiff_id)
  have hl := mfderiv_comp_apply (f:=a.action g) (g:=(i : Z→M)) (x:=z)
    (i.contMDiff.mdifferentiableAt (by simp)) (ha.mdifferentiableAt (by simp)) w
  have hr := mfderiv_comp_apply (f:=(i : Z→M)) (g:=b.action g) (x:=z)
    (hb.mdifferentiableAt (by simp)) (i.contMDiff.mdifferentiableAt (by simp)) w
  have h : (i : Z→M) ∘ a.action g = b.action g ∘ (i : Z→M) := funext (he g)
  rw [h] at hl
  exact hr.symm.trans hl

/-- Inverting the actual moving native spatial action sends a
transported original tangent vector back to itself. -/
theorem actual_markedSpatialActionJet_inv_apply
    (a : SmoothAction D G W Z) (b : SmoothAction D G E M)
    (i : C^∞⟮IZ,Z;IM,M⟯) (he : ∀ g z, i (a.action g z) = b.action g (i z))
    (g : G) (z : Z) (v : E) :
    actualMarkedSpatialActionJet b i g⁻¹ (a.action g z) (actualMarkedSpatialActionJet b i g z v) = v := by
  rw [← actual_markedSpatialActionJet_mul a b i he, inv_mul_cancel]
  have hOne : b.action (1 : G) = id := funext b.one
  unfold actualMarkedSpatialActionJet
  rw [hOne, mfderiv_id]
  rfl

/-- Ambient form preservation pulled back from the actual
book symplectic-action predicate; the two evaluation points are
the distinct original moving marks. -/
theorem actual_markedSpatialActionJet_preserves
    [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M]
    (a : SmoothAction D G W Z) (b : SmoothAction D G E M)
    (i : C^∞⟮IZ,Z;IM,M⟯) (he : ∀ g z, i (a.action g z) = b.action g (i z))
    (om : SymplecticForm E M) (hω : b.IsSymplectic om)
    (g : G) (z : Z) (v w : E) :
    Form.eval₂ om.form (i (a.action g z))
      (actualMarkedSpatialActionJet b i g z v) (actualMarkedSpatialActionJet b i g z w) =
      Form.eval₂ om.form (i z) v w := by
  rw [he g z]
  exact (actual_original_pullbackFibre_eval (b.action g) om.form (i z) v w).symm.trans
    (congrArg (fun η : Form E M 2 ↦ Form.eval₂ η (i z) v w) (hω g))

/-- The actual conjugation integrand still sends the common
marked tangent to the correct original marked tangent. -/
theorem actual_markedHaarIntegrandValue_marking
    (a : SmoothAction D G W Z) (b₀ : SmoothAction D G E M) (b₁ : SmoothAction D G F N)
    (i₀ : C^∞⟮IZ,Z;IM,M⟯) (i₁ : C^∞⟮IZ,Z;IN,N⟯) (L : Z→E→L[ℝ]F)
    (he₀ : ∀ g z, i₀ (a.action g z) = b₀.action g (i₀ z))
    (he₁ : ∀ g z, i₁ (a.action g z) = b₁.action g (i₁ z))
    (hLmark : ∀ z w, L z (actualMarkedEmbeddingJet i₀ z w) = actualMarkedEmbeddingJet i₁ z w)
    (g : G) (z : Z) (w : W) :
    actualMarkedHaarIntegrandValue a b₀ b₁ i₀ i₁ L z (actualMarkedEmbeddingJet i₀ z w) g =
      actualMarkedEmbeddingJet i₁ z w := by
  let y := a.action g z
  let w' : W := (mfderiv IZ IZ (a.action g) z : W→L[ℝ]W) w
  let d₁ := actualMarkedSpatialActionJet b₁ i₁
  change d₁ g⁻¹ y (L y
    (actualMarkedSpatialActionJet b₀ i₀ g z (actualMarkedEmbeddingJet i₀ z w))) = _
  calc
    _ = d₁ g⁻¹ y (L y (actualMarkedEmbeddingJet i₀ y w')) :=
      congrArg (fun u : E ↦ d₁ g⁻¹ y (L y u)) (actual_markedEmbeddingJet_natural a b₀ i₀ he₀ g z w)
    _ = d₁ g⁻¹ y (actualMarkedEmbeddingJet i₁ y w') := congrArg (d₁ g⁻¹ y) (hLmark y w')
    _ = d₁ g⁻¹ y (d₁ g z (actualMarkedEmbeddingJet i₁ z w)) :=
      congrArg (d₁ g⁻¹ y) (actual_markedEmbeddingJet_natural a b₁ i₁ he₁ g z w).symm
    _ = _ := actual_markedSpatialActionJet_inv_apply a b₁ i₁ he₁ g z _

/-- With one argument in the common marked tangent, each
conjugated value has the exact same original mixed pairing.
Only this one marked slot is controlled here. -/
theorem actual_markedHaarIntegrandValue_mixed
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    [IsManifold 𝓘(ℝ,E) ∞ M] [IsManifold 𝓘(ℝ,F) ∞ N]
    (a : SmoothAction D G W Z) (b₀ : SmoothAction D G E M) (b₁ : SmoothAction D G F N)
    (i₀ : C^∞⟮IZ,Z;IM,M⟯) (i₁ : C^∞⟮IZ,Z;IN,N⟯) (L : Z→E→L[ℝ]F)
    (he₀ : ∀ g z, i₀ (a.action g z) = b₀.action g (i₀ z))
    (he₁ : ∀ g z, i₁ (a.action g z) = b₁.action g (i₁ z))
    (ω₀ : SymplecticForm E M) (ω₁ : SymplecticForm F N)
    (hPres₀ : b₀.IsSymplectic ω₀) (hPres₁ : b₁.IsSymplectic ω₁)
    (hLcross : ∀ (z : Z) (v : E) (w : W),
      Form.eval₂ ω₁.form (i₁ z) (L z v) (actualMarkedEmbeddingJet i₁ z w) =
        Form.eval₂ ω₀.form (i₀ z) v (actualMarkedEmbeddingJet i₀ z w))
    (g : G) (z : Z) (v : E) (w : W) :
    Form.eval₂ ω₁.form (i₁ z) (show F from actualMarkedHaarIntegrandValue a b₀ b₁ i₀ i₁ L z v g)
      (actualMarkedEmbeddingJet i₁ z w) = Form.eval₂ ω₀.form (i₀ z) v (actualMarkedEmbeddingJet i₀ z w) := by
  let y := a.action g z
  let w' : W := (mfderiv IZ IZ (a.action g) z : W→L[ℝ]W) w
  let d₀ := actualMarkedSpatialActionJet b₀ i₀
  let d₁ := actualMarkedSpatialActionJet b₁ i₁
  let u := L y (d₀ g z v)
  have hr : a.action g⁻¹ y = z := by
    change a.action g⁻¹ (a.action g z) = z
    rw [← a.mul, inv_mul_cancel, a.one]
  have ht := actual_markedSpatialActionJet_inv_apply a b₁ i₁ he₁ g z (actualMarkedEmbeddingJet i₁ z w)
  change Form.eval₂ ω₁.form (i₁ z) (d₁ g⁻¹ y u) (actualMarkedEmbeddingJet i₁ z w) = _
  calc
    _ = Form.eval₂ ω₁.form (i₁ y) u (d₁ g z (actualMarkedEmbeddingJet i₁ z w)) := by
      have h := actual_markedSpatialActionJet_preserves a b₁ i₁ he₁ ω₁ hPres₁ g⁻¹ y
        u (d₁ g z (actualMarkedEmbeddingJet i₁ z w))
      rw [hr, ht] at h
      exact h
    _ = Form.eval₂ ω₁.form (i₁ y) u (actualMarkedEmbeddingJet i₁ y w') :=
      congrArg (Form.eval₂ ω₁.form (i₁ y) u) (actual_markedEmbeddingJet_natural a b₁ i₁ he₁ g z w)
    _ = Form.eval₂ ω₀.form (i₀ y) (d₀ g z v) (actualMarkedEmbeddingJet i₀ y w') := hLcross y (d₀ g z v) w'
    _ = Form.eval₂ ω₀.form (i₀ y) (d₀ g z v) (d₀ g z (actualMarkedEmbeddingJet i₀ z w)) :=
      congrArg (Form.eval₂ ω₀.form (i₀ y) (d₀ g z v)) (actual_markedEmbeddingJet_natural a b₀ i₀ he₀ g z w).symm
    _ = _ := actual_markedSpatialActionJet_preserves a b₀ i₀ he₀ ω₀ hPres₀ g z v _

#print axioms actual_markedEmbeddingJet_natural
#print axioms actual_markedSpatialActionJet_inv_apply
#print axioms actual_markedSpatialActionJet_preserves
#print axioms actual_markedHaarIntegrandValue_marking
#print axioms actual_markedHaarIntegrandValue_mixed
end CannasHarness.Smooth.Ch30ActualMarkedBundles
