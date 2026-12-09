import CannasHarness.CodexAIGCUnnumbered17HodgePairingPositive
import CannasHarness.CodexAIGCUnnumbered17L2CompactHodgeAdjoint

/-! Cannas da Silva §17.1, PDF107:b001. The same actual Hodge pairing
on smooth forms is positive definite, symmetric and bilinear, and
makes the exterior differential and metric codifferential adjoints.
The standard Euclidean model uses its canonical volume measure. -/
set_option autoImplicit false
noncomputable section
open Module MeasureTheory
open scoped Manifold ContDiff
namespace CannasHarness.Smooth.Ch17CanonicalHodgePairing
open Ch17HodgeCovector Ch17IntegratedAdjoint Ch17HodgeOverlap Ch17VariableHodgeStar
  Ch17TopFormLinearity Ch17CompactTopIntegral Ch17HodgePositivity
  Ch17EuclideanStokes Ch17ManifoldHodgeLaplacian

variable {n k l : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (L2Coordinates n) M] [IsManifold 𝓘(ℝ, L2Coordinates n) ∞ M]
  [T2Space M] [CompactSpace M]

omit [IsManifold 𝓘(ℝ, L2Coordinates n) ∞ M] [T2Space M] [CompactSpace M] in
private theorem formWedgeTo_add_left {q : ℕ} (h : k+l=q)
    (A A' : Form (L2Coordinates n) M k) (B : Form (L2Coordinates n) M l) :
    formWedgeTo (l2Frame n) h (A+A') B =
      formWedgeTo (l2Frame n) h A B + formWedgeTo (l2Frame n) h A' B := by
  subst q
  funext x
  exact map_add ((wedgeCAMCLM (l2Frame n)).flip (B x)) (A x) (A' x)

omit [IsManifold 𝓘(ℝ, L2Coordinates n) ∞ M] [T2Space M] [CompactSpace M] in
private theorem formWedgeTo_smul_left {q : ℕ} (h : k+l=q) (r : ℝ)
    (A : Form (L2Coordinates n) M k) (B : Form (L2Coordinates n) M l) :
    formWedgeTo (l2Frame n) h (r • A) B = r • formWedgeTo (l2Frame n) h A B := by
  subst q
  funext x
  exact map_smul ((wedgeCAMCLM (l2Frame n)).flip (B x)) r (A x)

private def pairingDensityLeftLinear (h : k+l=n+1) (g : RiemannianMetric (L2Coordinates n) M)
    (ho : PositiveAtlas (l2Frame n) M) (hg : MetricCoefficientsSmooth (l2Frame n) g)
    (B : SmoothForms (E := L2Coordinates n) (M := M) k) :
    SmoothForms (E := L2Coordinates n) (M := M) k →ₗ[ℝ]
       SmoothForms (E := L2Coordinates n) (M := M) (n+1) where
  toFun A := ⟨formWedgeTo (l2Frame n) h A.1 (manifoldHodgeStar (l2Frame n) h g B.1),
    formWedgeTo_isSmooth _ h _ _ A.2 (manifoldHodgeStar_isSmooth _ ho h g hg _ B.2)⟩
  map_add' A A' := by
    apply Subtype.ext
    exact formWedgeTo_add_left h A.1 A'.1 _
  map_smul' r A := by
    apply Subtype.ext
    exact formWedgeTo_smul_left h r A.1 _

/-- The literal integrated pairing on the smooth form submodule. -/
def canonicalHodgePairing (h : k+l=n+1) (g : RiemannianMetric (L2Coordinates n) M)
    (ho : PositiveAtlas (l2Frame n) M) (hg : MetricCoefficientsSmooth (l2Frame n) g) :
    SmoothForms (E := L2Coordinates n) (M := M) k →ₗ[ℝ]
    SmoothForms (E := L2Coordinates n) (M := M) k →ₗ[ℝ] ℝ := by
  let L (B : SmoothForms (E := L2Coordinates n) (M := M) k) :=
    (compactTopIntegralLinear volume (l2Frame n)).comp (pairingDensityLeftLinear h g ho hg B)
  have hL (A B : SmoothForms (E := L2Coordinates n) (M := M) k) :
      L B A = L A B := compactHodgePairing_symm volume (l2Frame n) ho h g _ _
  exact LinearMap.mk₂ ℝ (fun A B => L B A)
    (fun A A' B => map_add (L B) A A')
    (fun r A B => map_smul (L B) r A)
    (fun A B B' => by rw [hL A (B+B'), hL A B, hL A B', map_add])
    (fun r A B => by rw [hL A (r • B), hL A B, map_smul])

@[simp] theorem canonicalHodgePairing_apply (h : k+l=n+1)
    (g : RiemannianMetric (L2Coordinates n) M)
    (ho : PositiveAtlas (l2Frame n) M) (hg : MetricCoefficientsSmooth (l2Frame n) g)
    (A B : SmoothForms (E := L2Coordinates n) (M := M) k) :
    canonicalHodgePairing h g ho hg A B =
      compactHodgePairing volume (l2Frame n) h g A.1 B.1 := rfl

theorem canonicalHodgePairing_symm (h : k+l=n+1) (g : RiemannianMetric (L2Coordinates n) M)
    (ho : PositiveAtlas (l2Frame n) M) (hg : MetricCoefficientsSmooth (l2Frame n) g)
    (A B : SmoothForms (E := L2Coordinates n) (M := M) k) :
    canonicalHodgePairing h g ho hg A B = canonicalHodgePairing h g ho hg B A :=
  compactHodgePairing_symm volume (l2Frame n) ho h g A.1 B.1

theorem canonicalHodgePairing_nonneg (h : k+l=n+1) (g : RiemannianMetric (L2Coordinates n) M)
    (ho : PositiveAtlas (l2Frame n) M) (hg : MetricCoefficientsSmooth (l2Frame n) g)
    (A : SmoothForms (E := L2Coordinates n) (M := M) k) :
    0 ≤ canonicalHodgePairing h g ho hg A A :=
  compactHodgePairing_self_nonneg volume (l2Frame n) ho h g hg A.1 A.2

theorem canonicalHodgePairing_self_pos_iff (h : k+l=n+1) (g : RiemannianMetric (L2Coordinates n) M)
    (ho : PositiveAtlas (l2Frame n) M) (hg : MetricCoefficientsSmooth (l2Frame n) g)
    (A : SmoothForms (E := L2Coordinates n) (M := M) k) :
    0 < canonicalHodgePairing h g ho hg A A ↔ A ≠ 0 := by
  constructor
  · intro hp hA
    subst A
    simp at hp
  · intro hA
    exact compactHodgePairing_self_pos volume (l2Frame n) ho h g hg A.1 A.2
      (fun h0 => hA (Subtype.ext h0))

theorem canonicalHodgePairing_self_eq_zero_iff (h : k+l=n+1)
    (g : RiemannianMetric (L2Coordinates n) M)
    (ho : PositiveAtlas (l2Frame n) M) (hg : MetricCoefficientsSmooth (l2Frame n) g)
    (A : SmoothForms (E := L2Coordinates n) (M := M) k) :
    canonicalHodgePairing h g ho hg A A = 0 ↔ A = 0 := by
  constructor
  · intro h0
    by_contra hA
    exact ((canonicalHodgePairing_self_pos_iff h g ho hg A).2 hA).ne' h0
  · rintro rfl
    simp only [map_zero]

theorem canonicalHodgePairing_adjoint (h : k+(l+1)=n+1)
    (g : RiemannianMetric (L2Coordinates n) M)
    (ho : PositiveAtlas (l2Frame n) M) (hg : MetricCoefficientsSmooth (l2Frame n) g)
    (A : SmoothForms (E := L2Coordinates n) (M := M) k)
    (B : SmoothForms (E := L2Coordinates n) (M := M) (k+1)) :
    canonicalHodgePairing (show (k+1)+l=n+1 by omega) g ho hg
        ⟨A.1.exteriorDerivative, realExteriorDerivative_isSmooth _ A.2⟩ B =
      canonicalHodgePairing h g ho hg A
        ⟨manifoldMetricCodifferential (l2Frame n) (by omega) g B.1,
          manifoldMetricCodifferential_isSmooth _ ho (by omega) g hg _ B.2⟩ :=
  Ch17L2CompactHodgeAdjoint.compactTopIntegral_hodgeAdjoint ho h g hg A.1 B.1 A.2 B.2

#print axioms canonicalHodgePairing
#print axioms canonicalHodgePairing_apply
#print axioms canonicalHodgePairing_symm
#print axioms canonicalHodgePairing_nonneg
#print axioms canonicalHodgePairing_self_pos_iff
#print axioms canonicalHodgePairing_self_eq_zero_iff
#print axioms canonicalHodgePairing_adjoint

end CannasHarness.Smooth.Ch17CanonicalHodgePairing
