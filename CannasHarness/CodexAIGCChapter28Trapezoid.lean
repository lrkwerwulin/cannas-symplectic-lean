import CannasHarness.CodexAIGCChapter28TriangleDelzant

/-! §28.1 PDF185:b008, PDF186:b001. For the drawn horizontally
widened trapezoid, p/q is horizontal run per unit vertical height.
The local integral smoothness obstruction occurs precisely at q ≠ 1
for the primitive rational oblique edge direction. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open scoped BigOperators Matrix
open Set
namespace CannasHarness.Delzant.Ch28Trapezoid
local notation "V" => Fin 2 → ℝ
local notation "Z" => Fin 2 → ℤ

def normals (p q : ℤ) : Fin 4 → Z := ![![-1,0],![0,-1],![0,1],![q,p]]
def bounds (p q : ℤ) (w h : ℝ) : Fin 4 → ℝ := ![0,0,h,q*w+p*h]

def region (s w h : ℝ) : Set V :=
  {x | 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 1 ≤ h ∧ x 0 + s*x 1 ≤ w+s*h}

private theorem projection (p q : ℤ) (x : V) :
    dualProjection (normals p q) x = ![-x 0,-x 1,x 1,(q:ℝ)*x 0+(p:ℝ)*x 1] := by
  funext i
  fin_cases i <;> rw [dualProjection,Fin.sum_univ_two] <;>
    simp [normals]
  ring

theorem halfspace_eq_region (p q : ℤ) (hq : 0 < q) (w h : ℝ) :
    halfspacePolytope (normals p q) (bounds p q w h) = region (p/q) w h := by
  have hqr : (0:ℝ) < q := by exact_mod_cast hq
  ext x
  change (∀ f, dualProjection (normals p q) x f ≤ bounds p q w h f) ↔ _
  rw [projection]
  simp only [Fin.forall_fin_succ,Fin.forall_fin_zero, and_true,Matrix.cons_val_zero,
    Matrix.cons_val_succ]
  change (-x 0 ≤ 0 ∧ -x 1 ≤ 0 ∧ x 1 ≤ h ∧
      (q:ℝ)*x 0 + (p:ℝ)*x 1 ≤ q*w+p*h) ↔
    (0 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 1 ≤ h ∧ x 0 + ((p:ℝ)/q)*x 1 ≤ w+((p:ℝ)/q)*h)
  have hsc (z : ℝ) : (q:ℝ)*((p:ℝ)/q*z) = p*z := by
    field_simp
  have hlast : ((q:ℝ)*x 0 + p*x 1 ≤ q*w+p*h) ↔
      x 0 + ((p:ℝ)/q)*x 1 ≤ w+((p:ℝ)/q)*h := by
    have he : (q:ℝ)*(x 0 + ((p:ℝ)/q)*x 1) ≤ q*(w+((p:ℝ)/q)*h) ↔
        x 0 + ((p:ℝ)/q)*x 1 ≤ w+((p:ℝ)/q)*h := mul_le_mul_iff_right₀ hqr
    simpa only [mul_add,hsc] using he
  rw [hlast,neg_nonpos,neg_nonpos]

def lowerCorner (s w h : ℝ) : V := ![w+s*h,0]
def upperCorner (w h : ℝ) : V := ![w,h]

def obliqueFace (s w h : ℝ) : Set V :=
  {x ∈ region s w h | x 0 + s*x 1 = w+s*h}

theorem obliqueFace_eq_segment (s w h : ℝ) (hs : 0 ≤ s) (hw : 0 ≤ w) (hh : 0 < h) :
    obliqueFace s w h = segment ℝ (lowerCorner s w h) (upperCorner w h) := by
  ext x
  constructor
  · rintro ⟨⟨_,hy0,hyh,_⟩,hx⟩
    refine ⟨1-x 1/h,x 1/h,sub_nonneg.mpr ((div_le_iff₀ hh).mpr (by simpa using hyh)),
      div_nonneg hy0 hh.le,by ring,?_⟩
    funext j
    fin_cases j
    · change (1-x 1/h)*(w+s*h)+(x 1/h)*w = x 0
      field_simp
      nlinarith [congrArg (fun z : ℝ => z*h) hx]
    · change (1-x 1/h)*0+(x 1/h)*h = x 1
      field_simp; ring
  · rintro ⟨a,b,ha,hb,hab,rfl⟩
    change (0 ≤ a*(w+s*h)+b*w ∧ 0 ≤ a*0+b*h ∧ a*0+b*h ≤ h ∧
      (a*(w+s*h)+b*w)+s*(a*0+b*h) ≤ w+s*h) ∧
      (a*(w+s*h)+b*w)+s*(a*0+b*h) = w+s*h
    have he : (a*(w+s*h)+b*w)+s*(a*0+b*h) = w+s*h := by
      linear_combination (w+s*h)*hab
    refine ⟨⟨add_nonneg (mul_nonneg ha (add_nonneg hw (mul_nonneg hs hh.le)))
      (mul_nonneg hb hw),by simpa using mul_nonneg hb hh.le,?_,he.le⟩,he⟩
    simpa using (mul_le_mul_of_nonneg_right (show b ≤ 1 by linarith) hh.le)

theorem obliqueFace_isEdge (s w h : ℝ) (hs : 0 ≤ s) (hw : 0 ≤ w) (hh : 0 < h) :
    IsEdge (region s w h) (obliqueFace s w h) := by
  refine ⟨?_,⟨fun _ hz => hz.1,?_⟩,?_⟩
  · rw [obliqueFace_eq_segment s w h hs hw hh]
    exact convex_segment (𝕜 := ℝ) _ _
  · intro x hx y hy z hz hseg
    obtain ⟨a,b,ha,hb,hab,rfl⟩ := hseg
    refine ⟨hx,?_⟩
    have hx' : x 0+s*x 1 ≤ w+s*h := hx.2.2.2
    have hy' : y 0+s*y 1 ≤ w+s*h := hy.2.2.2
    have he : a*(x 0+s*x 1)+b*(y 0+s*y 1) = w+s*h := by
      have hz' : (a*x 0+b*y 0)+s*(a*x 1+b*y 1) = w+s*h := hz.2
      linear_combination hz'
    have hsum : a*(w+s*h-(x 0+s*x 1))+b*(w+s*h-(y 0+s*y 1)) = 0 := by
      linear_combination (w+s*h)*hab - he
    have hu : a*(w+s*h-(x 0+s*x 1)) = 0 := by
      linarith [mul_nonneg ha.le (sub_nonneg.mpr hx'),mul_nonneg hb.le (sub_nonneg.mpr hy')]
    exact (sub_eq_zero.mp ((mul_eq_zero.mp hu).resolve_left ha.ne')).symm
  · rw [obliqueFace_eq_segment s w h hs hw hh,vectorSpan_segment,vsub_eq_sub]
    apply finrank_span_singleton
    intro he
    have hcoord := congrFun he 1
    change h-0 = 0 at hcoord
    linarith

def lowerHorizontal : Z := ![-1,0]
def obliqueDirection (p q : ℤ) : Z := ![-p,q]

theorem oblique_endpoint_difference (p q : ℤ) (hq : 0 < q) (w h : ℝ) :
    upperCorner w h = lowerCorner (p/q) w h +
      (h/(q:ℝ)) • (fun j => (obliqueDirection p q j : ℝ)) := by
  have hq' : (q:ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  funext j
  fin_cases j
  · change w = w+(p:ℝ)/q*h + h/q*(((-p:ℤ):ℝ))
    push_cast
    ring
  · change h = 0+h/q*q
    field_simp; ring

theorem oblique_lattice_basis_iff (p q : ℤ) (hq : 0 < q) :
    (∃ b : Module.Basis (Fin 2) ℤ Z, b 0 = lowerHorizontal ∧ b 1 = obliqueDirection p q)
      ↔ q = 1 := by
  constructor
  · rintro ⟨b,h0,h1⟩
    let e : Z := ![0,1]
    have he := congrFun (b.sum_repr e) 1
    rw [Fin.sum_univ_two,h0,h1] at he
    change b.repr e 0 * 0 + b.repr e 1 * q = 1 at he
    rw [mul_zero,zero_add] at he
    have hu : IsUnit q := isUnit_of_mul_isUnit_right (he.symm ▸ isUnit_one)
    rcases Int.isUnit_iff.mp hu with h | h
    · exact h
    · omega
  · rintro rfl
    let L : Z ≃ₗ[ℤ] Z :=
      { toFun := fun x => ![-x 0 - p*x 1,x 1]
        invFun := fun x => ![-x 0 - p*x 1,x 1]
        left_inv := by intro x; ext j; fin_cases j <;> simp
        right_inv := by intro x; ext j; fin_cases j <;> simp
        map_add' := by
          intro x y; ext j; fin_cases j
          · simp; ring
          · rfl
        map_smul' := by
          intro a x; ext j; fin_cases j
          · simp; ring
          · rfl }
    refine ⟨(Pi.basisFun ℤ _).map L,?_,?_⟩ <;>
      (funext j; fin_cases j <;>
        norm_num [L,lowerHorizontal,obliqueDirection,Pi.basisFun_apply,Pi.single_apply])

theorem obliqueDirection_primitive (p q : ℤ) (hg : p.gcd q = 1) :
    Ch28UnitTriangle.IsPrimitive (obliqueDirection p q) := by
  intro a u hu
  have h0 : -p = a * u 0 := congrFun hu 0
  have h1 : q = a * u 1 := congrFun hu 1
  have he := Int.gcd_eq_gcd_ab p q
  rw [hg] at he
  have h : (1:ℤ) = a * (-(u 0) * Int.gcdA p q + u 1 * Int.gcdB p q) := by
    calc
      (1:ℤ) = p * Int.gcdA p q + q * Int.gcdB p q := he
      _ = (-(-p)) * Int.gcdA p q + q * Int.gcdB p q := by ring
      _ = _ := by rw [h0,h1]; ring
  exact Int.isUnit_iff.mp (isUnit_of_mul_isUnit_left (h ▸ isUnit_one))

theorem no_lattice_basis_at_taller_rational_corner (p q : ℤ) (hp : 0 < p) (hpq : p < q) :
    ¬ ∃ b : Module.Basis (Fin 2) ℤ Z, b 0 = lowerHorizontal ∧ b 1 = obliqueDirection p q := by
  rw [oblique_lattice_basis_iff p q (hp.trans hpq)]
  omega

#print axioms obliqueDirection_primitive
#print axioms no_lattice_basis_at_taller_rational_corner
#print axioms obliqueFace_isEdge
#print axioms halfspace_eq_region
#print axioms obliqueFace_eq_segment
#print axioms oblique_endpoint_difference
#print axioms oblique_lattice_basis_iff
end CannasHarness.Delzant.Ch28Trapezoid
