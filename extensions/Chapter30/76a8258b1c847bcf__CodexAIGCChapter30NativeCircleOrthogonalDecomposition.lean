import CannasHarness.CodexAIGCChapter30NativeCircleOrthogonalPlane

/-! Orthogonal finite decomposition into genuine integer rotation planes.
The real model has a genuinely invariant scalar product; no orientation
of the manifold or independent identification with a weighted
symplectic chart is asserted. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 6500000

noncomputable section
open scoped Manifold ContDiff Topology InnerProductSpace
open Set Filter Function Module
open ContinuousLinearMap
open CannasHarness.Smooth.Ch30CartanPrincipal
open CannasHarness.Smooth.NativeCartanExcision.NativeCircleAction

namespace CannasHarness.Smooth.NativeCartanExcision

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M]
  {a : NativeCircleAction E M} {p : M}

namespace NativeCircleTangentRotationPlane

theorem generator_stable (P : NativeCircleTangentRotationPlane a p) {x : E}
    (hx : x ∈ P.subspace) : circleTangentGenerator a p x ∈ P.subspace := by
  obtain ⟨u,v,rfl⟩ := Submodule.mem_span_pair.mp hx
  rw [map_add,map_smul,map_smul,P.gen_v,P.gen_w]
  exact P.subspace.add_mem
    (P.subspace.smul_mem _ (P.subspace.smul_mem _ P.w_mem))
    (P.subspace.smul_mem _ (P.subspace.smul_mem _ P.v_mem))

theorem generator_stable_orthogonal (P : NativeCircleTangentRotationPlane a p)
    (hskew : ∀ v w : E, ⟪circleTangentGenerator a p v,w⟫_ℝ +
      ⟪v,circleTangentGenerator a p w⟫_ℝ = 0)
    {x : E} (hx : x ∈ P.subspaceᗮ) : circleTangentGenerator a p x ∈ P.subspaceᗮ := by
  apply (P.subspace.mem_orthogonal _).2
  intro y hy
  have h := (P.subspace.mem_orthogonal x).1 hx _ (P.generator_stable hy)
  simpa only [h,zero_add] using hskew y x

variable [FiniteDimensional ℝ E]

theorem sup_inf_orthogonal (P : NativeCircleTangentRotationPlane a p)
    {U : Submodule ℝ E} (hPU : P.subspace ≤ U) :
    P.subspace ⊔ (U ⊓ P.subspaceᗮ) = U := by
  apply le_antisymm (sup_le hPU inf_le_left)
  intro x hx
  let K := P.subspace
  let y := K.orthogonalProjectionOnto x
  have hz : x - y.val ∈ U ⊓ Kᗮ := ⟨U.sub_mem hx (hPU y.property),
    Submodule.sub_starProjection_mem_orthogonal (K := K) x⟩
  have hyS : y.val ∈ K ⊔ (U ⊓ Kᗮ) := Submodule.mem_sup_left y.property
  have hzS : x - y.val ∈ K ⊔ (U ⊓ Kᗮ) := Submodule.mem_sup_right hz
  have H := (K ⊔ (U ⊓ Kᗮ)).add_mem hzS hyS
  simpa only [sub_add_cancel] using H

omit [FiniteDimensional ℝ E] in
theorem inf_orthogonal_lt (P : NativeCircleTangentRotationPlane a p)
    {U : Submodule ℝ E} (hPU : P.subspace ≤ U) :
    U ⊓ P.subspaceᗮ < U := by
  apply lt_of_le_of_ne inf_le_left
  intro h
  have hv : P.v ∈ U ⊓ P.subspaceᗮ := by
    rw [h]
    exact hPU P.v_mem
  have h0 := (P.subspace.mem_orthogonal P.v).1 hv.2 _ P.v_mem
  rw [P.norm_v] at h0
  exact one_ne_zero h0

end NativeCircleTangentRotationPlane

variable [IsManifold 𝓘(ℝ,E) ∞ M] [FiniteDimensional ℝ E]

/-- Extract an integer plane inside any actual nonzero invariant
subspace by the restriction of the actual infinitesimal generator. -/
theorem exists_nativeCircleTangentRotationPlane_in
    (hp : p ∈ a.fixedLocus)
    (hinj : Injective (circleTangentGenerator a p))
    (hskew : ∀ v w : E, ⟪circleTangentGenerator a p v,w⟫_ℝ +
      ⟪v,circleTangentGenerator a p w⟫_ℝ = 0)
    (U : Submodule ℝ E) (hU : U ≠ ⊥)
    (hstable : ∀ x ∈ U, circleTangentGenerator a p x ∈ U) :
    ∃ P : NativeCircleTangentRotationPlane a p, P.subspace ≤ U ∧ 0 < P.weight := by
  letI : Nontrivial U := Submodule.nontrivial_iff_ne_bot.mpr hU
  let A : U →ₗ[ℝ] U := (circleTangentGenerator a p).toLinearMap.restrict hstable
  have hAj : Injective A := fun u v h => Subtype.ext (hinj (congrArg Subtype.val h))
  have hAskew (u v : U) : ⟪A u,v⟫_ℝ + ⟪u,A v⟫_ℝ = 0 := hskew u.val v.val
  obtain ⟨v,w,b,hb,hv,hw,huv,hAw,hBw⟩ := exists_orthonormal_skew_rotation_pair A hAj hAskew
  have hAv' : circleTangentGenerator a p v.val = b • w.val := congrArg Subtype.val hAw
  have hAw' : circleTangentGenerator a p w.val = (-b) • v.val := congrArg Subtype.val hBw
  have hv' : ⟪v.val,v.val⟫_ℝ = 1 := hv
  have hw' : ⟪w.val,w.val⟫_ℝ = 1 := hw
  have huv' : ⟪v.val,w.val⟫_ℝ = 0 := huv
  have hwu' : ⟪w.val,v.val⟫_ℝ = 0 := (real_inner_comm _ _).trans huv'
  obtain ⟨k,hk⟩ := circleTangentTime_rotation_rate_integer a hp hv' hwu' hAv' hAw'
  have hkp : 0 < k := by exact_mod_cast (show (0:ℝ) < (k:ℝ) from hk ▸ hb)
  let P : NativeCircleTangentRotationPlane a p :=
    ⟨v.val,w.val,k,hkp.ne',hv',hw',huv',by rw [hk]; exact hAv',by rw [hk]; exact hAw'⟩
  refine ⟨P,Submodule.span_le.2 ?_,hkp⟩
  intro x hx
  change x ∈ ({v.val,w.val} : Set E) at hx
  rcases Set.mem_insert_iff.mp hx with rfl | hx
  · exact v.property
  · rw [Set.mem_singleton_iff] at hx
    exact hx ▸ w.property

/-- Pairwise orthogonal weight planes whose span exhausts the prescribed
invariant subspace. The fold is the actual submodule sum. -/
def NativeCircleRotationDecomposition (a : NativeCircleAction E M) (p : M)
    (U : Submodule ℝ E) : Prop :=
  ∃ L : List (NativeCircleTangentRotationPlane a p),
    (∀ P ∈ L, P.subspace ≤ U ∧ 0 < P.weight) ∧
    L.Pairwise (fun (P Q : NativeCircleTangentRotationPlane a p) => Q.subspace ≤ P.subspaceᗮ) ∧
    (L.map NativeCircleTangentRotationPlane.subspace).foldr (· ⊔ ·) ⊥ = U

/-- True full orthogonal decomposition into actual radian integer
rotation planes, by descending finite dimension on the orthogonal
complement. This is for an actual fixed point with a genuine
invariant real inner product, not an assumed circle character splitting. -/
theorem nativeCircleTangentOrthogonalDecomposition
    (hp : p ∈ a.fixedLocus)
    (hi : ∀ᶠ x in 𝓝 p, x ∈ a.fixedLocus → x = p)
    (hmetric : ∀ (g : Circle) (v w : E),
      ⟪a.translateD g p v,a.translateD g p w⟫_ℝ = ⟪v,w⟫_ℝ) :
    NativeCircleRotationDecomposition a p ⊤ := by
  classical
  let A := circleTangentGenerator a p
  have hk : A.ker = ⊥ := by
    rw [show A.ker = (circleTangentGenerator a p).ker from rfl,
      ← circleCommonFixedTangent_eq_generator_ker a p hp]
    exact (native_circleFixed_isolated_iff_no_fixed_tangent a hp).1 hi
  have hj : Injective A := LinearMap.ker_eq_bot.mp hk
  have hskew := circleTangentGenerator_skew a hp hmetric
  have main (U : Submodule ℝ E) (hU : ∀ x ∈ U, A x ∈ U) :
      NativeCircleRotationDecomposition a p U := by
    generalize hn : Module.finrank ℝ U = n
    induction n using Nat.strong_induction_on generalizing U with
    | h n ih =>
      by_cases hz : U = ⊥
      · subst U
        exact ⟨[],by simp,List.Pairwise.nil,rfl⟩
      obtain ⟨P,hPU,hP⟩ := exists_nativeCircleTangentRotationPlane_in hp hj hskew U hz hU
      let V := U ⊓ P.subspaceᗮ
      have hvlt : Module.finrank ℝ V < n := hn ▸
        Submodule.finrank_lt_finrank_of_lt (P.inf_orthogonal_lt hPU)
      have hV (x : E) (hx : x ∈ V) : A x ∈ V :=
        ⟨hU x hx.1,P.generator_stable_orthogonal hskew hx.2⟩
      obtain ⟨L,hL,hOrth,hSpan⟩ := ih (Module.finrank ℝ V) hvlt V hV rfl
      refine ⟨P::L,?_,?_,?_⟩
      · intro Q hQ
        rcases List.mem_cons.mp hQ with rfl | hQ
        · exact ⟨hPU,hP⟩
        · exact ⟨(hL Q hQ).1.trans inf_le_left,(hL Q hQ).2⟩
      · exact List.pairwise_cons.mpr ⟨fun Q hQ => (hL Q hQ).1.trans inf_le_right,hOrth⟩
      · change P.subspace ⊔ (L.map NativeCircleTangentRotationPlane.subspace).foldr (· ⊔ ·) ⊥ = U
        rw [hSpan]
        exact P.sup_inf_orthogonal hPU
  exact main ⊤ (fun _ _ => Submodule.mem_top)

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
/-- The span of the actual pairwise orthogonal rotation planes has
exactly twice as many real dimensions as there are planes. -/
theorem circleRotationPlanes_span_finrank
    (L : List (NativeCircleTangentRotationPlane a p))
    (h : L.Pairwise (fun (P Q : NativeCircleTangentRotationPlane a p) => Q.subspace ≤ P.subspaceᗮ)) :
    Module.finrank ℝ ((L.map NativeCircleTangentRotationPlane.subspace).foldr (· ⊔ ·) ⊥ : Submodule ℝ E) =
      2 * L.length := by
  have hle (K : Submodule ℝ E) (Q : List (NativeCircleTangentRotationPlane a p))
      (hQ : ∀ P ∈ Q, P.subspace ≤ K) :
      (Q.map NativeCircleTangentRotationPlane.subspace).foldr (· ⊔ ·) ⊥ ≤ K := by
    induction Q with
    | nil => exact bot_le
    | cons P Q ih =>
      exact sup_le (hQ P (by simp)) (ih fun T hT => hQ T (List.mem_cons_of_mem _ hT))
  induction L with
  | nil =>
    change Module.finrank ℝ (⊥ : Submodule ℝ E) = 0
    exact finrank_bot ℝ E
  | cons P L ih =>
    obtain ⟨hP,hL⟩ := List.pairwise_cons.mp h
    let U := (L.map NativeCircleTangentRotationPlane.subspace).foldr (· ⊔ ·) ⊥
    have hU : U ≤ P.subspaceᗮ := hle (P.subspaceᗮ) L hP
    have hd : Disjoint P.subspace U := P.subspace.orthogonal_disjoint.mono_right hU
    have H := Submodule.finrank_sup_add_finrank_inf_eq P.subspace U
    rw [hd.eq_bot,finrank_bot,add_zero,P.subspace_finrank] at H
    change Module.finrank ℝ (P.subspace ⊔ U : Submodule ℝ E) = 2 * (L.length + 1)
    rw [H,show Module.finrank ℝ U = 2 * L.length from ih hL]
    omega

/-- Any actual isolated fixed point in a finite-dimensional invariant
real inner-product model has an even-dimensional tangent space. -/
theorem nativeCircleTangent_finrank_even
    (hp : p ∈ a.fixedLocus)
    (hi : ∀ᶠ x in 𝓝 p, x ∈ a.fixedLocus → x = p)
    (hmetric : ∀ (g : Circle) (v w : E),
      ⟪a.translateD g p v,a.translateD g p w⟫_ℝ = ⟪v,w⟫_ℝ) :
    ∃ n : ℕ, Module.finrank ℝ E = 2*n := by
  obtain ⟨L,_,hOrth,hspan⟩ := nativeCircleTangentOrthogonalDecomposition hp hi hmetric
  refine ⟨L.length,?_⟩
  have H := circleRotationPlanes_span_finrank L hOrth
  rwa [hspan,finrank_top] at H

end CannasHarness.Smooth.NativeCartanExcision
