import GenF
/-!
Las fórmulas de `GenF.lean` con la regla de alternancia (opción `regla` de `../k45/flex.py`). La idea es de Codex.

De cuatro puntos exteriores i < j < k < l, marcas o posteriores, los giros ijk y jkl no son los dos tapa si los
cuatro están en el mismo lado: si son marcas los cuatro, o si el primer alto va antes que i. Cuatro en tapa en un
mismo lado dan una configuración de la familia M23, que no tiene solución (`ES7.MarksCfg.fromChain`). `GenF` ya pide
que no sean los dos copa, así que los dos giros alternan.
-/
namespace GenR
open Sym GenF

def quad (p : Par) (i j k l : Nat) : List E :=
  if l < vk0 p then add [turn i j k, turn j k l] else add [turn i j k, turn j k l, (ord p 20 i).neg]

def extra (p : Par) : List E :=
  (combs 4 (mark p ++ posL p)).flatMap fun | [i, j, k, l] => quad p i j k l | _ => []

/-- La fórmula de `GenF` y, al final, las cláusulas de la regla. -/
def blocks (p : Par) : List (Block Atom) := GenF.blocks p ++ [fun _ => extra p]

end GenR
