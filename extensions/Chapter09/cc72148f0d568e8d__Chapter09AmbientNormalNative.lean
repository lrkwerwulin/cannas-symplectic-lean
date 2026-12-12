import CannasHarness.Chapter09AmbientNormalTopology
import CannasHarness.Chapter09OpenNativeImmersion
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3800000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch09AmbientNormalNative
open Ch09AmbientNormalTopology
variable {E F M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
  [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ,F) ∞ N]
local notation "IE" => 𝓘(ℝ,E)
local notation "IF" => 𝓘(ℝ,F)
local notation "IT" => ModelWithCorners.tangent IE
local notation "IZ" => ModelWithCorners.prod IF IT

def ambientProduct (W : TopologicalSpace.Opens M) (z : N×TangentBundle IE W) :
    N×TangentBundle IE M := (z.1,tangentMap IE IE (Subtype.val : W→M) z.2)

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [T2Space M] [IsManifold 𝓘(ℝ,F) ∞ N] in
theorem ambientProduct_smooth (W : TopologicalSpace.Opens M) :
    ContMDiff IZ IZ ∞ (ambientProduct (E := E) (N := N) W) :=
  contMDiff_fst.prodMk
    (((contMDiff_subtype_val (I := IE) (U := W) (n := ∞)).contMDiff_tangentMap (m := ∞) (by simp)).comp
      contMDiff_snd)

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [T2Space M] [IsManifold 𝓘(ℝ,F) ∞ N] in
/-- Product of original N with the actual open tangent inclusion has
injective native differential, not merely an injective point map. -/
theorem ambientProduct_derivative_injective (W : TopologicalSpace.Opens M)
    (z : N×TangentBundle IE W) :
    Function.Injective (mfderiv IZ IZ (ambientProduct (E := E) (N := N) W) z) := by
  let d := (Diffeomorph.refl IF N ∞).prodCongr
    (Ch09OpenTangentTransport.tangentDiffeomorph (E := E) W)
  let a := Ch09OpenNativeImmersion.prodSubtype (Y := N)
    (Ch09OpenTangentTransport.tangentOpen (E := E) W)
  have ha : ContMDiff IZ IZ ∞ a :=
    Ch09OpenNativeImmersion.prodSubtype_smooth (J := IT) (F := F) (Y := N) _
  have hinja := Ch09OpenNativeImmersion.prodSubtype_mfderiv_injective (J := IT) (F := F)
    (Y := N) (Ch09OpenTangentTransport.tangentOpen (E := E) W) (d z)
  have hinjd : Function.Injective (mfderiv IZ IZ d z) :=
    (d.mfderivToContinuousLinearEquiv (by simp) z).injective
  have heq : ambientProduct (E := E) (N := N) W=a ∘ d := rfl
  rw [heq,mfderiv_comp z (ha.mdifferentiableAt (by simp)) (d.mdifferentiable (by simp) z)]
  exact hinja.comp hinjd

variable (W : TopologicalSpace.Opens M) (S : ClosedSubmanifold F N E W)
  (g : SmoothRiemannianMetric E W)
local notation "NX" => NormalBundle (E := E) (F := F) (ambientInclusion W S) (metricAlong W S g)
local instance : ChartedSpace E (OrthogonalNormalBundle S g) := Ch09GeneralNormalAtlas.nativeAtlas S g
local instance : IsManifold IE ∞ (OrthogonalNormalBundle S g) := Ch09GeneralNormalAtlas.native_manifold S g

@[implicit_reducible]
def nativeAtlas : ChartedSpace E NX :=
  Ch09NativeAtlasTransport.nativeAtlas (E := E) (normalHomeomorph W S g).symm

theorem native_manifold :
    letI := nativeAtlas W S g
    IsManifold IE ∞ NX :=
  Ch09NativeAtlasTransport.native_manifold (normalHomeomorph W S g).symm

def nativeDiffeomorph :
    letI := nativeAtlas W S g
    OrthogonalNormalBundle S g≃ₘ⟮IE,IE⟯NX := by
  letI := nativeAtlas W S g
  exact (Ch09NativeAtlasTransport.nativeDiffeomorph (normalHomeomorph W S g).symm).symm

theorem inclusion_formula :
    letI := nativeAtlas W S g
    (Subtype.val : NX→N×TangentBundle IE M)=
      ambientProduct (E := E) (N := N) W ∘
        (Subtype.val : OrthogonalNormalBundle S g→N×TangentBundle IE W) ∘
          (nativeDiffeomorph W S g).symm := by
  letI := nativeAtlas W S g
  funext n
  have hh := congrArg Subtype.val (to_from W S g n)
  calc
    n.val=(toAmbient W S g (fromAmbient W S g n)).val := hh.symm
    _=ambientProduct (E := E) (N := N) W (fromAmbient W S g n).val :=
      Prod.ext rfl (toAmbient_tangent W S g (fromAmbient W S g n))

/-- Actual ORIGINAL ambient normal inclusion is native C-infinity in
the constructed atlas on its ORIGINAL subspace topology. This is
proved after atlas transport; it is not part of an assumed witness. -/
theorem native_inclusion_smooth :
    letI := nativeAtlas W S g
    ContMDiff IE IZ ∞ (Subtype.val : NX→N×TangentBundle IE M) := by
  letI := nativeAtlas W S g
  rw [inclusion_formula W S g]
  exact (ambientProduct_smooth (E := E) (F := F) (N := N) W).comp
    ((Ch09GeneralNormalNative.native_inclusion_smooth S g).comp (nativeDiffeomorph W S g).symm.contMDiff)

theorem native_projection_smooth :
    letI := nativeAtlas W S g
    ContMDiff IE IF ∞ (fun n : NX=>n.val.1) := by
  letI := nativeAtlas W S g
  exact contMDiff_fst.comp (native_inclusion_smooth W S g)

/-- Actual native ambient normal inclusion is an IMMERSION. Native
injectivity is derived through actual open tangent transport, the
accepted original normal inclusion, and true diffeomorphism derivative. -/
theorem native_inclusion_derivative_injective :
    letI := nativeAtlas W S g
    ∀ n : NX,Function.Injective (mfderiv IE IZ (Subtype.val : NX→N×TangentBundle IE M) n) := by
  letI := nativeAtlas W S g
  letI := native_manifold W S g
  intro n
  let d := (nativeDiffeomorph W S g).symm
  let j : OrthogonalNormalBundle S g→N×TangentBundle IE W := Subtype.val
  let a := ambientProduct (E := E) (N := N) W
  have hj : ContMDiff IE IZ ∞ j := Ch09GeneralNormalNative.native_inclusion_smooth S g
  have ha : ContMDiff IZ IZ ∞ a := ambientProduct_smooth (E := E) (F := F) (N := N) W
  have hd : Function.Injective (mfderiv IE IE d n) :=
    (d.mfderivToContinuousLinearEquiv (by simp) n).injective
  have heq : (Subtype.val : NX→N×TangentBundle IE M)=a ∘ j ∘ d := inclusion_formula W S g
  rw [heq,mfderiv_comp n (ha.mdifferentiableAt (by simp))
    ((hj.comp d.contMDiff).mdifferentiableAt (by simp)),
    mfderiv_comp n (hj.mdifferentiableAt (by simp)) (d.mdifferentiable (by simp) n)]
  exact (ambientProduct_derivative_injective (E := E) (F := F) (N := N) W (j (d n))).comp
    ((Ch09GeneralNormalNative.native_inclusion_injective_mfderiv S g (d n)).comp hd)

#print axioms ambientProduct_smooth
#print axioms ambientProduct_derivative_injective
#print axioms native_manifold
#print axioms nativeDiffeomorph
#print axioms inclusion_formula
#print axioms native_inclusion_smooth
#print axioms native_projection_smooth
#print axioms native_inclusion_derivative_injective
end CannasHarness.Smooth.Ch09AmbientNormalNative
