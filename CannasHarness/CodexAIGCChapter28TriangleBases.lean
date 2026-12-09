import CannasHarness.CodexAIGCChapter28UnitTriangle

/-! §28.1 PDF187:b002: the standard triangle's actual supporting normals
are exactly two at every vertex and form integral lattice bases. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open scoped BigOperators Matrix
open Set
namespace CannasHarness.Delzant.Ch28UnitTriangle
local notation "Z" => Fin 2 → ℤ
local notation "R" => Fin 2 → ℝ

def incidentNormals (k : Fin 3) : Fin 2 → Fin 3 := ![![0,1],![1,2],![0,2]] k

private def basisOrigin : Z ≃ₗ[ℤ] Z := LinearEquiv.neg ℤ
private def basisRight : Z ≃ₗ[ℤ] Z where
  toFun x := ![x 1,x 1 - x 0]
  invFun x := ![x 0 - x 1,x 0]
  left_inv x := by ext j; fin_cases j <;> simp 
  right_inv x := by ext j; fin_cases j <;> simp 
  map_add' x y := by ext j; fin_cases j <;> first | (simp; done) | (simp; omega)
  map_smul' a x := by ext j; fin_cases j <;> simp [mul_sub]
private def basisTop : Z ≃ₗ[ℤ] Z where
  toFun x := ![x 1 - x 0,x 1]
  invFun x := ![x 1 - x 0,x 1]
  left_inv x := by ext j; fin_cases j <;> simp 
  right_inv x := by ext j; fin_cases j <;> simp 
  map_add' x y := by ext j; fin_cases j <;> first | (simp; done) | (simp; omega)
  map_smul' a x := by ext j; fin_cases j <;> simp [mul_sub]

def allVertexNormalBasis (k : Fin 3) : Module.Basis (Fin 2) ℤ Z :=
  (Pi.basisFun ℤ _).map (![basisOrigin,basisRight,basisTop] k)

theorem allVertexNormalBasis_apply (k : Fin 3) (i : Fin 2) :
    allVertexNormalBasis k i = normals (incidentNormals k i) := by
  funext j
  fin_cases k <;> fin_cases i <;> fin_cases j <;> norm_num [allVertexNormalBasis, incidentNormals, normals, basisOrigin, basisRight, basisTop, Pi.basisFun_apply, Pi.single_apply] <;> rfl

theorem incidentNormals_injective (k : Fin 3) : Function.Injective (incidentNormals k) := by
  intro i j h
  fin_cases k <;> fin_cases i <;> fin_cases j <;> first | rfl | contradiction

theorem incidentNormals_iff_active (k f : Fin 3) :
    f ∈ range (incidentNormals k) ↔ dualProjection normals (vertex k) f = bounds f := by
  fin_cases k <;> fin_cases f <;>
    rw [dualProjection, Fin.sum_univ_two] <;>
    simp [incidentNormals, normals, bounds, vertex]

theorem every_extremePoint_exact_active_normal_basis (p : R)
    (hp : p ∈ (halfspacePolytope normals bounds).extremePoints ℝ) :
    ∃ (face : Fin 2 ↪ Fin 3) (b : Module.Basis (Fin 2) ℤ Z),
      (∀ f, f ∈ range face ↔ dualProjection normals p f = bounds f) ∧
      (∀ i, normals (face i) = b i) := by
  rw [halfspace_extremePoints] at hp
  obtain ⟨k,rfl⟩ := hp
  exact ⟨⟨incidentNormals k,incidentNormals_injective k⟩,allVertexNormalBasis k,
    incidentNormals_iff_active k,fun i => (allVertexNormalBasis_apply k i).symm⟩

def supportingFace (f : Fin 3) : Set R :=
  {x ∈ halfspacePolytope normals bounds | dualProjection normals x f = bounds f}

theorem vertex_mem_supportingFace (k f : Fin 3) :
    vertex k ∈ supportingFace f ↔ f ∈ range (incidentNormals k) := by
  have hk : vertex k ∈ (halfspacePolytope normals bounds).extremePoints ℝ := by
    rw [halfspace_extremePoints]
    exact mem_range_self k
  change (vertex k ∈ halfspacePolytope normals bounds ∧ _) ↔ _
  rw [and_iff_right hk.1]
  exact (incidentNormals_iff_active k f).symm

theorem supportingFace_injective : Function.Injective supportingFace := by
  intro i j h
  have h0 := Set.ext_iff.mp h (vertex 0)
  have h1 := Set.ext_iff.mp h (vertex 1)
  have h2 := Set.ext_iff.mp h (vertex 2)
  simp only [vertex_mem_supportingFace] at h0 h1 h2
  fin_cases i <;> fin_cases j <;>
    simp [incidentNormals] at h0 h1 h2 ⊢

theorem supportingFace_isExtreme (f : Fin 3) :
    IsExtreme ℝ (halfspacePolytope normals bounds) (supportingFace f) := by
  refine ⟨fun _ hx => hx.1,?_⟩
  intro x hx y hy z hz hseg
  obtain ⟨a,b,ha,hb,hab,rfl⟩ := hseg
  refine ⟨hx,?_⟩
  have hx' : dualProjection normals x f ≤ bounds f := hx f
  have hy' : dualProjection normals y f ≤ bounds f := hy f
  have hz' := hz.2
  have he : dualProjection normals (a • x + b • y) f =
      a * dualProjection normals x f + b * dualProjection normals y f := by
    simp only [dualProjection,Fin.sum_univ_two,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring
  rw [he] at hz'
  have hA := mul_nonneg (le_of_lt ha) (sub_nonneg.mpr hx')
  have hB := mul_nonneg (le_of_lt hb) (sub_nonneg.mpr hy')
  have hP : a * (bounds f - dualProjection normals x f) = 0 := by nlinarith [congrArg (fun t : ℝ => t * bounds f) hab]
  exact (sub_eq_zero.mp ((mul_eq_zero.mp hP).resolve_left ha.ne')).symm

#print axioms supportingFace_isExtreme
#print axioms supportingFace_injective
#print axioms every_extremePoint_exact_active_normal_basis
end CannasHarness.Delzant.Ch28UnitTriangle
