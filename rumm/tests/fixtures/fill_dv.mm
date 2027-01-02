$( For `--fill-setvars`: the setvar to take is the one whose `$d` the theorem declares, not the
   first one which is unused. The statements are toys. $)
$c ( ) -> A. wff setvar |- $.
$( $j syntax 'wff'; syntax 'setvar'; syntax '|-' as 'wff'; $)
$v ph ps x y z $.
wph $f wff ph $.
wps $f wff ps $.
vx $f setvar x $.
vy $f setvar y $.
vz $f setvar z $.
wi $a wff ( ph -> ps ) $.
wal $a wff A. x ph $.
${ gen.1 $e |- ph $. gen $a |- A. x ph $. $}
${ $d x ph $. dum.1 $e |- A. x ph $. dum $a |- ph $. $}
${
  $d x ph $. $d y ps $.
  dum2.1 $e |- A. x ph $. dum2.2 $e |- A. y ps $.
  dum2 $a |- ( ph -> ps ) $.
$}
$( Only `z` will do. $)
${ $d z ph $. one.1 $e |- ph $. one $p |- ph $= ? $. $}
$( `x` or `z` for the first setvar, `x` alone for the second: taking `x` first is to be undone. $)
${
  $d x ph $. $d z ph $. $d x ps $.
  two.1 $e |- ph $. two.2 $e |- ps $.
  two $p |- ( ph -> ps ) $= ? $.
$}
$( None will do. $)
${ none.1 $e |- ph $. none $p |- ph $= ? $. $}
