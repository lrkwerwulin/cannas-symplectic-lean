import CannasHarness.HW23ExteriorContraction
import CannasHarness.HW23InvariantExterior

/-! The true contraction on the same smooth invariant exterior sections
as HW23.1(a). Smoothness and rotation transport are conditions on the
vector field itself, not assumptions about a Cartan differential. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2400000
noncomputable section
open ExteriorAlgebra Topology Set
open scoped Manifold ContDiff TensorProduct
namespace CannasHarness.HW23

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M]

def evaluateTangent {p : M} (v : TangentSpace I p) :
    Module.Dual ℝ (Module.Dual ℝ (TangentSpace I p)) where
  toFun w := w v
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def insertSection (X : (p : M) → TangentSpace I p) :
    Sections I M →ₗ[ℝ] Sections I M where
  toFun a p := fibreInsert (evaluateTangent I M (X p)) (a p)
  map_add' a b := funext fun p => map_add _ (a p) (b p)
  map_smul' r a := funext fun p => map_smul _ r (a p)

def paritySection (a : Sections I M) : Sections I M := fun p => parity (a p)

theorem insertSection_germ
    (X : (p : M) → TangentSpace I p)
    (hX : ContMDiff I I.tangent ∞ (fun p : M => (⟨p,X p⟩ : TangentBundle I M)))
    (p : M) {a : Sections I M} (ha : a ∈ germAlgebra I M p) :
    insertSection I M X a ∈ germAlgebra I M p ∧ paritySection I M a ∈ germAlgebra I M p := by
  induction ha using Algebra.adjoin_induction with
  | mem s hs =>
    rcases hs with ⟨U, hU, hz⟩ | ⟨f,U,hU,hf,rfl⟩ | ⟨w,U,hU,hw,rfl⟩
    · constructor
      · apply Algebra.subset_adjoin
        exact Or.inl ⟨U,hU,fun q hq => by simp [insertSection,hz q hq]⟩
      · apply Algebra.subset_adjoin
        exact Or.inl ⟨U,hU,fun q hq => by simp [paritySection,hz q hq]⟩
    · constructor
      · have he : insertSection I M X (fun q => algebraMap ℝ _ (f q)) = 0 := by
          funext q
          exact fibreInsert_scalar _ _
        rw [he]
        exact (germAlgebra I M p).zero_mem
      · have he : paritySection I M (fun q => algebraMap ℝ _ (f q)) =
            fun q => algebraMap ℝ _ (f q) := by
          funext q
          exact parity.commutes (f q)
        rw [he]
        exact Algebra.subset_adjoin (Or.inr (Or.inl ⟨f,U,hU,hf,rfl⟩))
    · constructor
      · apply Algebra.subset_adjoin
        refine Or.inr (Or.inl ⟨fun q => w q (X q),U,hU,?_,?_⟩)
        · exact hw.comp hX.contMDiffOn (fun _ hq => hq)
        · funext q
          exact fibreInsert_gen _ _
      · rw [show paritySection I M (fun q => ι ℝ (w q)) =
            -(fun q => ι ℝ (w q) : Sections I M) from funext (fun q => parity_ι (w q))]
        exact (germAlgebra I M p).neg_mem
          (Algebra.subset_adjoin (Or.inr (Or.inr ⟨w,U,hU,hw,rfl⟩)))
  | algebraMap r =>
    have h1 : insertSection I M X (algebraMap ℝ (Sections I M) r) = 0 := by
      funext q
      exact fibreInsert_scalar _ _
    have h2 : paritySection I M (algebraMap ℝ (Sections I M) r) =
        algebraMap ℝ (Sections I M) r := by
      funext q
      exact parity.commutes r
    rw [h1,h2]
    exact ⟨(germAlgebra I M p).zero_mem,(germAlgebra I M p).algebraMap_mem r⟩
  | add a b _ _ ha hb =>
    rw [map_add,show paritySection I M (a+b) = paritySection I M a + paritySection I M b from
      funext fun q => map_add parity (a q) (b q)]
    exact ⟨(germAlgebra I M p).add_mem ha.1 hb.1,(germAlgebra I M p).add_mem ha.2 hb.2⟩
  | mul a b hab hbb ha hb =>
    rw [show insertSection I M X (a*b) =
      insertSection I M X a * b + paritySection I M a * insertSection I M X b from
      funext fun q => fibreInsert_mul _ (a q) (b q),
      show paritySection I M (a*b) = paritySection I M a * paritySection I M b from
      funext fun q => map_mul parity (a q) (b q)]
    let G := germAlgebra I M p
    exact ⟨G.add_mem (G.mul_mem ha.1 hbb) (G.mul_mem ha.2 hb.1),G.mul_mem ha.2 hb.2⟩

variable [MulAction Circle M]

def RotationRelated (X : (p : M) → TangentSpace I p) : Prop :=
  ∀ (z : Circle) (p : M), mfderiv I I (fun q : M => z • q) p (X p) = X (z • p)

theorem insertSection_rotation
    (X : (p : M) → TangentSpace I p) (hX : RotationRelated I M X)
    (a : invariantForms I M) (z : Circle) (p : M) :
    rotationPull I M z p (insertSection I M X a.val (z • p)) = insertSection I M X a.val p := by
  let f := LinearMap.dualMap (mfderiv I I (fun q : M => z • q) p).toLinearMap
  let ev := evaluateTangent I M (X p)
  have he : ev.comp f = evaluateTangent I M (X (z • p)) := by
    ext w
    change w (mfderiv I I (fun q : M => z • q) p (X p)) = w (X (z • p))
    rw [hX z p]
  change ExteriorAlgebra.map f (fibreInsert (evaluateTangent I M (X (z • p)))
    (a.val (z • p))) = fibreInsert ev (a.val p)
  rw [← he, fibreInsert_natural]
  exact congrArg (fibreInsert ev) (a.property.2 z p)

def invariantInsert (X : (p : M) → TangentSpace I p)
    (hS : ContMDiff I I.tangent ∞ (fun p : M => (⟨p,X p⟩ : TangentBundle I M)))
    (hX : RotationRelated I M X) : invariantForms I M →ₗ[ℝ] invariantForms I M where
  toFun a := ⟨insertSection I M X a.val,
    fun p => (insertSection_germ I M X hS p (a.property.1 p)).1, insertSection_rotation I M X hX a⟩
  map_add' a b := Subtype.ext (map_add (insertSection I M X) a.val b.val)
  map_smul' r a := Subtype.ext (map_smul (insertSection I M X) r a.val)

variable (X : (p : M) → TangentSpace I p)
  (hS : ContMDiff I I.tangent ∞ (fun p : M => (⟨p,X p⟩ : TangentBundle I M)))
  (hX : RotationRelated I M X)

theorem invariantInsert_super {i : ℕ} {a : invariantForms I M}
    (ha : a ∈ formDegree I M (invariantForms I M) i) (b : invariantForms I M) :
    invariantInsert I M X hS hX (a*b) = invariantInsert I M X hS hX a * b +
      (-1:ℝ)^i • (a * invariantInsert I M X hS hX b) := by
  apply Subtype.ext
  funext q
  exact fibreInsert_super _ (ha q) (b.val q)

theorem invariantInsert_degree {i : ℕ} {a : invariantForms I M}
    (ha : a ∈ formDegree I M (invariantForms I M) i) :
    invariantInsert I M X hS hX a ∈ formDegree I M (invariantForms I M) (i-1) :=
  fun q => fibreInsert_degree _ (ha q)

theorem invariantInsert_killZero {a : invariantForms I M}
    (ha : a ∈ formDegree I M (invariantForms I M) 0) :
    invariantInsert I M X hS hX a = 0 := by
  apply Subtype.ext
  funext q
  exact fibreInsert_zero_degree _ (ha q)

#print axioms insertSection_germ
#print axioms insertSection_rotation
#print axioms invariantInsert_super
#print axioms invariantInsert_degree
#print axioms invariantInsert_killZero

end CannasHarness.HW23
