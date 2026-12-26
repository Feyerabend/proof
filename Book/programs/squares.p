var n;
procedure square[x]; return x * x;
begin
  n is 1;
  while n <= 5 do begin
    call square[n]; print rval; n is n + 1
  end
end.
