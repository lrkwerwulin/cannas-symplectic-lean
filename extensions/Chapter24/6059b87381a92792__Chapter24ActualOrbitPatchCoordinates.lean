import CannasHarness.Chapter24ActualOrbitPatchProjection

/-! Local coordinates on the unchanged orbit quotient. Descend the
actual second coordinate using the actual open quotient projection. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000
noncomputable section
open Set Function Topology Manifold TopologicalSpace
open scoped ContDiff Manifold

namespace CannasHarness.Smooth.Ch24ActualOrbitPatchCoordinates

open Ch24ActualOrbitPatchProjection Ch24ActualSaturatedInverseWindow

/-- The actual points `(1,v)` in the actual open product. -/
def nativeOrbitUnit {H F : Type} [One H] [TopologicalSpace H] [TopologicalSpace F]
    (B : Opens F) (v : B) : nativeSaturatedProductDomain (H := H) B :=
  ⟨(1,v.val),mem_univ _,v.property⟩

/-- Genuine multiplication on the first factor of the actual product. -/
def nativeOrbitProductLeft {H F : Type} [Mul H] [TopologicalSpace H] [TopologicalSpace F]
    (B : Opens F) (g : H) (x : nativeSaturatedProductDomain (H := H) B) :
    nativeSaturatedProductDomain (H := H) B :=
  ⟨(g*x.val.1,x.val.2),mem_univ _,x.property.2⟩

variable {C K H M F : Type}
  [NormedAddCommGroup C] [NormedSpace ℝ C]
  [NormedAddCommGroup K] [NormedSpace ℝ K]
  [Group H] [TopologicalSpace H] [ChartedSpace C H]
  [TopologicalSpace M] [ChartedSpace K M] [TopologicalSpace F]
  (α : SmoothAction C H K M) (B : Opens F) (R : Opens M)

local notation "Q" => NativeActionOrbitQuotient α
local notation "π" => nativeActionOrbitProjection α
local notation "O" => nativeOrbitPatchOpen α R
local notation "q" => nativeOrbitPatchProjection α R
local notation "T" => nativeSaturatedProductDomain (H := H) B
local notation "u" => nativeOrbitUnit (H := H) B

variable (d : nativeSaturatedProductDomain (H := H) B ≃ₜ R)

/-- Literal second coordinate of the actual product inverse. -/
def nativeOrbitSecond (x : R) : B :=
  ⟨(d.symm x).val.2,(d.symm x).property.2⟩

local notation "s" => nativeOrbitSecond B R d

omit [Group H] in
theorem nativeOrbitSecond_continuous : Continuous s :=
  ((continuous_snd.comp continuous_subtype_val).comp d.symm.continuous).subtype_mk _

theorem nativeOrbitSecond_unit (v : B) : s (d (u v)) = v := by
  apply Subtype.ext
  change (d.symm (d (u v))).val.2 = v.val
  rw [d.symm_apply_apply]
  rfl

variable (hEqu : ∀ (g : H) (z : nativeSaturatedProductDomain (H := H) B),
    (d (nativeOrbitProductLeft B g z)).val = α.action g (d z).val)

include hEqu in
/-- Every actual orbit transporter leaves the actual second
coordinate unchanged. The first coordinate is multiplied literally. -/
theorem nativeOrbitSecond_repInvariant (x y : R) (g : H) (h : α.action g y.val = x.val) :
    s x = s y := by
  let z := d.symm y
  let z' := nativeOrbitProductLeft B g z
  have hy : d z = y := d.apply_symm_apply y
  have hx : d z' = x := by
    apply Subtype.ext
    exact (hEqu g z).trans ((congrArg (fun m : R ↦ α.action g m.val) hy).trans h)
  have hs : d.symm x = z' := (congrArg d.symm hx).symm.trans (d.symm_apply_apply z')
  apply Subtype.ext
  have hm := congrArg (fun m : T ↦ m.val.2) hs
  exact hm

/-- The original quotient class represented by the actual center
section at v. No chart-based topology is put on the quotient. -/
def nativeOrbitUnitToPatch (v : B) : O := q (d (u v))

local notation "j" => nativeOrbitUnitToPatch α B R d

include hEqu in
theorem nativeOrbitUnitToPatch_second (x : R) : j (s x) = q x := by
  let z := d.symm x
  let z₀ := u (s x)
  have hZ : nativeOrbitProductLeft B z.val.1 z₀ = z := by
    apply Subtype.ext
    exact Prod.ext (mul_one _) rfl
  have hmove := hEqu z.val.1 z₀
  have hdZ : d z = x := d.apply_symm_apply x
  rw [hZ,hdZ] at hmove
  apply Subtype.ext
  exact ((nativeActionOrbitProjection_eq_iff α x.val (d z₀).val).mpr ⟨z.val.1,hmove.symm⟩).symm

include hEqu in
theorem nativeOrbitUnitToPatch_bijective : Bijective j := by
  constructor
  · intro v w hvw
    have hπ := congrArg (Subtype.val : O → Q) hvw
    obtain ⟨g,hg⟩ := (nativeActionOrbitProjection_eq_iff α _ _).mp hπ
    exact (nativeOrbitSecond_unit B R d v).symm.trans
      ((nativeOrbitSecond_repInvariant α B R d hEqu (d (u v)) (d (u w)) g hg).trans
        (nativeOrbitSecond_unit B R d w))
  · intro y
    obtain ⟨x,hx⟩ := (nativeOrbitPatchProjection_openQuotient α R).surjective y
    exact ⟨s x,(nativeOrbitUnitToPatch_second α B R d hEqu x).trans hx⟩

theorem nativeOrbitUnitToPatch_continuous : Continuous j := by
  have hu : Continuous (u : B → T) :=
    (continuous_const.prodMk continuous_subtype_val).subtype_mk _
  exact (nativeOrbitPatchProjection_openQuotient α R).continuous.comp (d.continuous.comp hu)

/-- Coordinate equivalence between actual quotient open image and
the actual parameter, with continuity of its coordinate function
descended through the genuine open quotient map. -/
def nativeOrbitPatchHomeomorph : O ≃ₜ B := by
  let e : B ≃ O := Equiv.ofBijective j (nativeOrbitUnitToPatch_bijective α B R d hEqu)
  have hq := (nativeOrbitPatchProjection_openQuotient α R).isQuotientMap
  have hEq : (e.symm : O → B) ∘ q = s := by
    funext x
    change e.symm (q x) = s x
    rw [← nativeOrbitUnitToPatch_second α B R d hEqu x]
    exact e.symm_apply_apply (s x)
  refine ⟨e.symm,?_,nativeOrbitUnitToPatch_continuous α B R d⟩
  have hC : Continuous ((e.symm : O → B) ∘ q) := by
    rw [hEq]
    exact nativeOrbitSecond_continuous B R d
  exact hq.continuous_iff.mpr hC

theorem nativeOrbitPatchHomeomorph_coord (x : R) :
    nativeOrbitPatchHomeomorph α B R d hEqu (q x) = s x := by
  change (Equiv.ofBijective j (nativeOrbitUnitToPatch_bijective α B R d hEqu)).symm (q x) = s x
  rw [← nativeOrbitUnitToPatch_second α B R d hEqu x]
  exact (Equiv.ofBijective j (nativeOrbitUnitToPatch_bijective α B R d hEqu)).symm_apply_apply (s x)

theorem nativeOrbitPatchHomeomorph_inv (v : B) :
    (nativeOrbitPatchHomeomorph α B R d hEqu).symm v = j v := rfl

/-- Explicit patch certificate: what both chart functions do on the
actual quotient representatives, and their exact open domains. -/
structure NativeOrbitPatchChart where
  chart : OpenPartialHomeomorph Q F
  source_eq : chart.source = (O : Set Q)
  target_eq : chart.target = (B : Set F)
  coordinate : ∀ x : R, chart (π x.val) = (s x).val
  inverse_coordinate : ∀ v : B, chart.symm v.val = π (d (u v)).val

/-- Convert the open-subtype homeomorphism to a genuine
OpenPartialHomeomorph on the original ambient quotient carrier. -/
def nativeOrbitPatchChartOfProduct (hB : Nonempty B) : NativeOrbitPatchChart α B R d := by
  let h := nativeOrbitPatchHomeomorph α B R d hEqu
  let hO : Nonempty O := Nonempty.map h.symm hB
  let iQ := (O).openPartialHomeomorphSubtypeCoe hO
  let iF := B.openPartialHomeomorphSubtypeCoe hB
  let e := (iQ.symm.trans h.toOpenPartialHomeomorph).trans iF
  have hQs : iQ.source = univ := (O).openPartialHomeomorphSubtypeCoe_source hO
  have hQt : iQ.target = (O : Set Q) := (O).openPartialHomeomorphSubtypeCoe_target hO
  have hFs : iF.source = univ := B.openPartialHomeomorphSubtypeCoe_source hB
  have hFt : iF.target = (B : Set F) := B.openPartialHomeomorphSubtypeCoe_target hB
  have hEs : e.source = (O : Set Q) := by
    simp [e,hQt,hFs]
  have hEt : e.target = (B : Set F) := by
    simp [e,hQs,hFt]
  refine ⟨e,hEs,hEt,?_,?_⟩
  · intro x
    have hx₀ : iQ.symm (iQ (q x)) = q x :=
      iQ.left_inv (hQs.symm ▸ (mem_univ (q x)))
    have hx : iQ.symm (π x.val) = q x := hx₀
    change (h (iQ.symm (π x.val))).val = (s x).val
    rw [hx]
    exact congrArg Subtype.val (nativeOrbitPatchHomeomorph_coord α B R d hEqu x)
  · intro v
    have hv : iF.symm v.val = v :=
      iF.left_inv (hFs.symm ▸ (mem_univ v))
    change (h.symm (iF.symm v.val)).val = π (d (u v)).val
    rw [hv,nativeOrbitPatchHomeomorph_inv α B R d hEqu]
    rfl

#print axioms nativeOrbitSecond_continuous
#print axioms nativeOrbitSecond_repInvariant
#print axioms nativeOrbitUnitToPatch_bijective
#print axioms nativeOrbitPatchHomeomorph_coord
#print axioms nativeOrbitPatchChartOfProduct
end CannasHarness.Smooth.Ch24ActualOrbitPatchCoordinates

