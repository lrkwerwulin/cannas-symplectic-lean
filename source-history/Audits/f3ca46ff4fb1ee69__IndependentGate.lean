import CannasHarness.Chapter30ActualEquivariantCoisotropicLinearExtension

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
noncomputable section
open Set Function MeasureTheory
namespace ActualEquivariantCoisotropicLinearRaw
open CannasHarness.Smooth.Ch30ActualCoisotropicLinearExtension

abbrev TwoPlaneProd := ℝ×ℝ
abbrev TwoPlaneFun := Fin 2→ℝ

/-- Independent literal test with two genuinely different ambient
model types. Only marked embeddings, the actual cross actions and
equality of restricted alternating forms are provided. -/
theorem original_distinct_models_no_comparison_input {H : Type}
    [Group H] [TopologicalSpace H] [T2Space H] [IsTopologicalGroup H] [CompactSpace H]
    [MeasurableSpace H] [BorelSpace H]
    (A : LinearMap.BilinForm ℝ TwoPlaneProd) (B : LinearMap.BilinForm ℝ TwoPlaneFun)
    (p : ℝ→ₗ[ℝ]TwoPlaneProd) (q : ℝ→ₗ[ℝ]TwoPlaneFun)
    (a : H→*(TwoPlaneProd≃L[ℝ]TwoPlaneProd)) (b : H→*(TwoPlaneFun≃L[ℝ]TwoPlaneFun))
    (k : H→*(ℝ≃L[ℝ]ℝ))
    (ha : Continuous (fun x : H×TwoPlaneProd ↦ a x.1 x.2))
    (hb : Continuous (fun x : H×TwoPlaneFun ↦ b x.1 x.2))
    (hp : Injective p) (hq : Injective q)
    (hpa : ∀ g t, a g (p t) = p (k g t)) (hqb : ∀ g t, b g (q t) = q (k g t))
    (hA : A.Nondegenerate) (hB : B.Nondegenerate) (hAltA : A.IsAlt) (hAltB : B.IsAlt)
    (hsa : ∀ g x y, A (a g x) (a g y) = A x y)
    (hsb : ∀ g x y, B (b g x) (b g y) = B x y)
    (hc : ∀ v, (∀ t, A v (p t) = 0) → ∃ x, p x = v)
    (hD : ∀ t u, B (q t) (q u) = A (p t) (p u)) :
    ∃ e : TwoPlaneProd ≃L[ℝ] TwoPlaneFun,
      (∀ g v, e (a g v) = b g (e v)) ∧ (∀ t, e (p t) = q t) ∧
      (∀ v w, B (e v) (e w) = A v w) := by
  have hrank : Module.finrank ℝ TwoPlaneProd = Module.finrank ℝ TwoPlaneFun := by
    simp [TwoPlaneProd,TwoPlaneFun,Module.finrank_prod]
  obtain ⟨e,he,hs,hg⟩ := exists_actual_equivariant_coisotropic_linear_extension
    A B p q a b k ha hb hp hq hpa hqb hA hB hAltA hAltB hsa hsb hc hD hrank
  exact ⟨e,hg,he,hs⟩

abbrev PhaseFour := TwoPlaneProd × TwoPlaneProd

def rawPhaseSkew : LinearMap.BilinForm ℝ PhaseFour :=
  LinearMap.mk₂ ℝ (fun x y : PhaseFour ↦
    x.1.1*y.2.1 + x.1.2*y.2.2 - x.2.1*y.1.1 - x.2.2*y.1.2)
    (by intros; simp only [Prod.fst_add,Prod.snd_add]; ring)
    (by
      intro c m n
      change (c*m.1.1)*n.2.1 + (c*m.1.2)*n.2.2 - (c*m.2.1)*n.1.1 - (c*m.2.2)*n.1.2 =
        c*(m.1.1*n.2.1 + m.1.2*n.2.2 - m.2.1*n.1.1 - m.2.2*n.1.2)
      ring)
    (by intros; simp only [Prod.fst_add,Prod.snd_add]; ring)
    (by
      intro c m n
      change m.1.1*(c*n.2.1) + m.1.2*(c*n.2.2) - m.2.1*(c*n.1.1) - m.2.2*(c*n.1.2) =
        c*(m.1.1*n.2.1 + m.1.2*n.2.2 - m.2.1*n.1.1 - m.2.2*n.1.2)
      ring)

def rawTangent : TwoPlaneProd→ₗ[ℝ]PhaseFour := (LinearMap.id : TwoPlaneProd→ₗ[ℝ]TwoPlaneProd).prod 0

def rawBadShear : PhaseFour→ₗ[ℝ]PhaseFour :=
  { toFun := fun x ↦ ((x.1.1+x.2.2,x.1.2),x.2)
    map_add' := by
      intro x y
      refine Prod.ext (Prod.ext ?_ rfl) rfl
      simp only [Prod.fst_add,Prod.snd_add]
      ring
    map_smul' := by
      intro r x
      refine Prod.ext (Prod.ext ?_ rfl) rfl
      change r*x.1.1 + r*x.2.2 = r*(x.1.1+x.2.2)
      ring }

/-- The mixed comparison itself need not be symplectic, even for
the same standard four-dimensional pair and an actual nonsymmetric
shear. This is why the half-defect correction is mathematically
necessary; no such claim is made about the average by itself. -/
theorem raw_actual_mixed_comparison_can_fail_full_pairing :
    ∃ L : ActualTangentCrossComparison rawPhaseSkew rawPhaseSkew rawTangent rawTangent,
      rawPhaseSkew (L.lin ((0,0),(1,0))) (L.lin ((0,0),(0,1))) ≠
      rawPhaseSkew ((0,0),(1,0)) ((0,0),(0,1)) := by
  let L : ActualTangentCrossComparison rawPhaseSkew rawPhaseSkew rawTangent rawTangent :=
    {lin := rawBadShear
     fixes := by intro t; simp [rawTangent,rawBadShear]
     cross := by intro x t; simp [rawTangent,rawBadShear,rawPhaseSkew]}
  exact ⟨L,by norm_num [L,rawBadShear,rawPhaseSkew]⟩

#print axioms original_distinct_models_no_comparison_input
#print axioms raw_actual_mixed_comparison_can_fail_full_pairing
end ActualEquivariantCoisotropicLinearRaw
